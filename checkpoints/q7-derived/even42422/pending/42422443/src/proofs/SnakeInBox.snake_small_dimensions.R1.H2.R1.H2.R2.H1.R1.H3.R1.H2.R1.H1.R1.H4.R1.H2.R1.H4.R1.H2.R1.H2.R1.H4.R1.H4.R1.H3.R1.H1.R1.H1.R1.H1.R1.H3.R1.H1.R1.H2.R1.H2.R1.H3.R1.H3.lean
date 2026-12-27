import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 792721500716531744) (lf 57349)) (node (lf 6912548903) (lf 105563317338136) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 98415686582284) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3227993) (lf 8117459201921619902512) (lf 900812293645844612)) (node (lf 7315169293) (lf 138550948364346) (lf 7315169293) (lf 7315169293)) (node (lf 184724396580942) (lf 1071941381091909658) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 8560289126291302236172) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87421711769747) (lf 13087653934) (lf 9445795942803289505896) (lf 87421711769747)) (node (lf 1466535) (lf 8265006121918684200988) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 1112518865097424988) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 9445732842930482954254) (lf 2023639) (lf 2023639))) (node (node (lf 122606218043535) (lf 109964250431534) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665309) (lf 1035944475950366804) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 6493992579054663139336) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 122060555403356) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204363) (lf 3326251) (lf 1153009474127659040) (lf 1204363)) (node (lf 57727649128485) (lf 116558702215196) (lf 57727649128485) (lf 57727649128485)) (node (lf 15570903238) (lf 12013649934) (lf 15570903238) (lf 15570903238)) (node (lf 136904835899593) (lf 6493974566855176880140) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014782356905990) (lf 3408231) (lf 8781650074967428808752) (lf 1216014782356905990)) (node (lf 131403519221903) (lf 123159530176596) (lf 131403519221903) (lf 131403519221903)) (node (lf 696403) (lf 90165322604580) (lf 696403) (lf 696403)) (node (lf 140753327947952) (lf 9530114062) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 51129237069837) (lf 15436636262) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120705081) (lf 9150539910550412492830) (lf 8120705081) (lf 8120705081)) (node (lf 123709890978005) (lf 6936606350433440595976) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114816747) (lf 103364830920736) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293657) (lf 1135014320964337722) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 9371954912317672259668) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 8117414143935113560072) (lf 141302345474209) (lf 141302345474209)) (node (lf 14167680482238152835136) (lf 720660608143589402) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 8117360116132747804708) (lf 11074117765)) (node (lf 101716168319113) (lf 139648580960286) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 12617932860) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3473779) (lf 8707854103567829532742) (lf 2080579607)) (node (lf 12953460911) (lf 138555109113976) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 999895882286219312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 8191075022739054264334) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124059) (lf 8412724196293774934056) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 8707502788712033533960) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 129753378816036) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1008894837821505688) (lf 116561655914580) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 630578722608611336) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 8781641045777941495816) (lf 7315726437) (lf 7315726437)) (node (lf 141303956119745) (lf 8781442897289941483546) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 999889283538616356) (lf 11208351879)) (node (lf 401421) (lf 123156980039726) (lf 401421) (lf 401421)) (node (lf 7449747535) (lf 16577822828) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 8191246158425383026700) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410057) (lf 3359103) (lf 1071978764487606352) (lf 3825410057)) (node (lf 134702859493557) (lf 9150593950447406153752) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248956256280) (lf 135802974240838) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114389) (lf 8191147080333092323342) (lf 16712114389) (lf 16712114389))) (node (node (lf 52228882882575) (lf 1116979578335592478) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 1035937877941076026) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 6051225685288554807304) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 127555966140476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6778429477) (lf 1144037459983581280) (lf 6778429477) (lf 6778429477)) (node (lf 106115557171361) (lf 1071955126732570632) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 8117206980551277395980) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 8560289133987883630618) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286727) (lf 3211553) (lf 8707655924293503942688) (lf 286727)) (node (lf 11342766215) (lf 125354526933016) (lf 11342766215) (lf 11342766215)) (node (lf 178127595274244) (lf 1112510063635562508) (lf 178127595274244) (lf 178127595274244)) (node (lf 66527500738601) (lf 6051225687487578062860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 3244381) (lf 8781541988576371720240) (lf 1155211)) (node (lf 26941189316623) (lf 125357211287616) (lf 26941189316623) (lf 26941189316623)) (node (lf 22549364817) (lf 846764694902824992) (lf 22549364817) (lf 22549364817)) (node (lf 16040960177) (lf 8707908114877520871436) (lf 16040960177) (lf 16040960177))) (node (node (lf 120409073885339) (lf 13087752250) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 1117002669220626460) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1153042462899437660) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 96767358402586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627843104918) (lf 1144009972192886830) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 1026943873765376096) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838173) (lf 8117306057544056471560) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841401) (lf 140752253354076) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8560289137286418513952) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 136349911810076) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127556839325832) (lf 98415820800014) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638012073) (lf 8191075021639542636556) (lf 15638012073) (lf 15638012073))) (node (node (lf 113811198828687) (lf 3211625) (lf 8560181066288524214332) (lf 113811198828687)) (node (lf 1071961176731410598) (lf 123159664394326) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134155184283858) (lf 999889285216452644) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023669) (lf 129751902421006) (lf 2023669) (lf 2023669))) (node (node (lf 51131384602653) (lf 16913031292) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526453) (lf 7822257249148155150376) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218709) (lf 8190984947447971807240) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 122056528871456) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516209176) (lf 954870336271843392) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 9372063005305799114848) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668512) (lf 8191246156226359771144) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002305) (lf 6936714446720102334490) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 7305757420083579682852) (lf 1543577607)) (node (lf 128105521160329) (lf 116559507521576) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925315) (lf 1466448) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 792710505600253964) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893319) (lf 3408249) (lf 8707863110767084290118) (lf 10268893319)) (node (lf 434227) (lf 9150395792063801491480) (lf 434227) (lf 434227)) (node (lf 6510272597) (lf 1044931878560006192) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 6493992582353198022670) (lf 2007157) (lf 2007157))) (node (node (lf 990879889489084556) (lf 963877533110681628) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001394393243) (lf 9372080988917983051816) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451415) (lf 87970057289736) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067180221) (lf 108863462883376) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453062808) (lf 126457260564582) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567473) (lf 806241099449761800) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315693605) (lf 9445732839631948070920) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 8781496940485470027802) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8781641061171104284708) (lf 1122313)) (node (lf 892965) (lf 13423247412) (lf 892965) (lf 892965)) (node (lf 5302181903) (lf 17181335680) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324271) (lf 9445624755439914237964) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101165808427158) (lf 3473791) (lf 1153052355081388112) (lf 101165808427158)) (node (lf 1098981675520925874) (lf 8264898035527627112476) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255152219) (lf 1112518863621029958) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 7305757407988951777294) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 783718703467708456) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362575925) (lf 1008916280579457088) (lf 4362575925) (lf 4362575925)) (node (lf 9371954918371161194654) (lf 693629114774667272) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 13288210502) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 1135033563021803622) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288670369) (lf 639588120886624268) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 8781289767206029213708) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326221) (lf 8781713113267584204826) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 8191201133424225517600) (lf 1138821)) (node (lf 11745419399) (lf 139648178307096) (lf 11745419399) (lf 11745419399)) (node (lf 1468229558850871302) (lf 1044933529236733964) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 128108608659657) (lf 693631313797922828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 147336437276676) (lf 3211615) (lf 1044931877553176624) (lf 147336437276676)) (node (lf 7449468943) (lf 14228717652) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 1062947929088426016) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 9445795892225754628108) (lf 17248919785) (lf 17248919785))) (node (node (lf 8043618172539944263818) (lf 1638595) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9076653869361316282518) (lf 9150593952646429409308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 1153057309192093790) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 120956614574106) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022470681) (lf 1008905281906409524) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671898730676) (lf 1117018065336205412) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010313249) (lf 7305703361494888349704) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 140752387571806) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 872488965) (lf 3522869) (lf 8707908125872637149216) (lf 872488965)) (node (lf 97318121824421) (lf 102265185058846) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 12013797408) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 9445453618654073847820) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354310794) (lf 3309933) (lf 8707908141265799938108) (lf 927837191354310794)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (node (lf 16376365269) (lf 1062947929356861476) (lf 16376365269) (lf 16376365269)) (node (lf 2007219) (lf 6493947546356924235790) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020038606860) (lf 878307490654584856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526441) (lf 9150449844055423057960) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 9445363544462503018504) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492573) (lf 140748226822176) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910169) (lf 1026927930309902400) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 135800021213210) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 990866690986868744) (lf 15504023779) (lf 15504023779)) (node (lf 17249050873) (lf 8707601877799440515098) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8781496945983028166692) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 126455112319016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8634058124478226382986) (lf 14898937907) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389501029) (lf 8707655913298387664908) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671546503) (lf 3539321) (lf 8781713137456840015942) (lf 10671546503)) (node (lf 1482931) (lf 1117002668952191000) (lf 1482931) (lf 1482931)) (node (lf 6510272537) (lf 891816085010481203) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 8117306060842591354894) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853224588) (lf 1144021518205829148) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126003273486450842) (lf 9150593962542034059310) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 108860778528776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 127555160834096) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235063971) (lf 1135023667417153620) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 74772159815688) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307766132901) (lf 9445804897225986129928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 999883785980477466) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972293469052932) (lf 3178833) (lf 9445732855025110859812) (lf 1188972293469052932)) (node (lf 4094042149) (lf 139650057355316) (lf 4094042149) (lf 4094042149)) (node (lf 14966972615) (lf 1112485875318915098) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 1062926485121794060) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269787) (lf 13087473688) (lf 9445732885811436437596) (lf 1269787)) (node (lf 417831) (lf 6862999529118679597084) (lf 417831) (lf 417831)) (node (lf 6376087579) (lf 127550328799283) (lf 6376087579) (lf 6376087579)) (node (lf 9298276040562678857908) (lf 9445624756539425865742) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122606352326807) (lf 109964250382376) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140541) (lf 9150593972437638709312) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 9445426594857286320136) (lf 1843297) (lf 1843297)) (node (lf 115457138711701987074490430) (lf 130855172161606) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 810740302977712260) (lf 1144050657881211000) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7121298999747529801888) (lf 16577036300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777063) (lf 90169349013516) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293455) (lf 738678305187987488) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8781541979780278698016) (lf 1138823)) (node (lf 22542605918217) (lf 98966515908636) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 1071955127001006092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 8707556834106585333772) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112160656171146) (lf 3514795) (lf 8707854091473201627184) (lf 112160656171146)) (node (lf 97318524477583) (lf 16644636792) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 792723702357032996) (lf 14430134419) (lf 14430134419)) (node (lf 140753462198504) (lf 90169483231246) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 18143888236557) (lf 14362894422) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 7822176178857304195102) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 76974940848136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114833147) (lf 130852219371546) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793625) (lf 1144021519816441908) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671898681500) (lf 8412679184486756958292) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 70925010214945) (lf 8560081958509419560968) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889394241) (lf 140753327095916) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 106501) (lf 3473719) (lf 9445795903220870905888) (lf 106501)) (node (lf 128104447402121) (lf 123155906297886) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794253) (lf 11811577904) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 738667310071709708) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161207443) (lf 3309935) (lf 1062958370958999622) (lf 14161207443)) (node (lf 4362477609) (lf 139653010145376) (lf 4362477609) (lf 4362477609)) (node (lf 122609976631447) (lf 98418102501424) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 6051252710184853962766) (lf 2023603) (lf 2023603))) (node (node (lf 103914386186381) (lf 878288799225069596) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622825) (lf 1026930677478359080) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 6051171642093026263048) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68726792364093) (lf 11006509092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123705863938201) (lf 1135012668542779456) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 135805256138803) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 1071931485487497224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050817) (lf 8117360110635189665818) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 8707755005684329529380) (lf 10134560903)) (node (lf 876603) (lf 98967723868206) (lf 876603) (lf 876603)) (node (lf 129757137707148) (lf 15570231400) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127639781) (lf 8560136003903971360780) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1253401) (lf 3391869) (lf 1062970465587003472) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 8412670144302153367576) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120868889) (lf 1112518862949941308) (lf 8120868889) (lf 8120868889)) (node (lf 7852564533) (lf 9445471634152094990350) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 878307491057238046) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575931) (lf 1008916279774150708) (lf 4362575931) (lf 4362575931)) (node (lf 140202833862871) (lf 127552476479496) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 108864268189756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528088969251) (lf 1117015862219309152) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 999873890375589896) (lf 106115691323553) (lf 106115691323553)) (node (lf 1062977070778040484) (lf 6493893502061884063756) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211529) (lf 8560280126788628873242) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3293521) (lf 7305757426680649449520) (lf 110512261111941)) (node (lf 7315365937) (lf 123157785346106) (lf 7315365937) (lf 7315365937)) (node (lf 14966972559) (lf 990876586591281178) (lf 14966972559) (lf 14966972559)) (node (lf 17114718439) (lf 8560280119092047478796) (lf 17114718439) (lf 17114718439))) (node (node (lf 10404224882845128286226) (lf 13087522846) (lf 8781713149551467921500) (lf 10404224882845128286226)) (node (lf 1515687) (lf 9297969746852769595420) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 130853897093200) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 8781641049076476379150) (lf 974935) (lf 974935))) (node (node (lf 87421577519247) (lf 1116999921246863400) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107741) (lf 9372062987713613070400) (lf 8389107741) (lf 8389107741)) (node (lf 53332690051105) (lf 8191075019440519381000) (lf 53332690051105) (lf 53332690051105)) (node (lf 140204578824415) (lf 15570108496) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1026919682161262724) (lf 86871619387416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9445602264933327044768) (lf 792710508217499660) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266394310) (lf 9395896332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 8707601881097975398432) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 8117360113933724549152) (lf 155653)) (node (lf 6912598055) (lf 13423018008) (lf 6912598055) (lf 6912598055)) (node (lf 21744091220) (lf 990868890009886732) (lf 21744091220) (lf 21744091220)) (node (lf 66527500755045) (lf 130851279847436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793297612932) (lf 3277145) (lf 8191246178216592326704) (lf 7379454317793297612932)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 22549241934) (lf 738678303241830432) (lf 22549241934) (lf 22549241934)) (node (lf 9372022478413690945710) (lf 8707863078881247084556) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 102815008792731) (lf 12080734260) (lf 9445804950002544263272) (lf 102815008792731)) (node (lf 1466519) (lf 9150449837458353291292) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1071977664975962163) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 9445804900524521013262) (lf 8658034793) (lf 8658034793))) (node (node (lf 122608365592719) (lf 1035935128356700206) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1117009269243183188) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 6936714436824497684488) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881518900173848766) (lf 127558113624156) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335435) (lf 3440943) (lf 8191345248612301635616) (lf 1335435)) (node (lf 31338833158153) (lf 117658213859356) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490503816) (lf 806234502782550030) (lf 13490503816) (lf 13490503816)) (node (lf 136904835899561) (lf 6936696424625011425292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014783430647814) (lf 3424615) (lf 8707908134668730171440) (lf 1216014783430647814)) (node (lf 131403384938639) (lf 125358553464916) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820755) (lf 98417297195044) (lf 6241820755) (lf 6241820755)) (node (lf 1007733) (lf 120955809267726) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569883) (lf 16644137080) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825541145) (lf 8412724190796216795166) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 7305541231908302716936) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114816731) (lf 108862389141536) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756950164884652056) (lf 1144016569262653498) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 9298185950421209350228) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668572) (lf 8560136001704948105224) (lf 140752589668572) (lf 140752589668572)) (node (lf 14167680481138641207360) (lf 8117288053041151606810) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 90169349832837) (lf 3350935) (lf 8191147092427720228900) (lf 90169349832837)) (node (lf 128104447385737) (lf 102265856147496) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925327) (lf 13288128563) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 8781388846397831544844) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838725143) (lf 3506547) (lf 8781641079862801956934) (lf 5838725143)) (node (lf 12953460905) (lf 139654620758136) (lf 12953460905) (lf 12953460905)) (node (lf 1108003719927611542) (lf 1112511165563125808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 8707583856803861233678) (lf 1859763) (lf 1859763))) (node (node (lf 121508719763613) (lf 864776899690758172) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 9150593959243499175976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 8781289765007005958152) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792886373586534460) (lf 130852890460196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8265006124671624773784) (lf 117661167542358) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 806222407751811080) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9445723832432693313544) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 7305757414586021543962) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 1062939679261327396) (lf 13355835527)) (node (lf 892977) (lf 138550143057966) (lf 892977) (lf 892977)) (node (lf 5436465167) (lf 15972810803) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930598604) (lf 8560181039900245147660) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929289) (lf 3383707) (lf 1153043558988234832) (lf 88520954929289)) (node (lf 134702859460773) (lf 9371954879332323426328) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 1112510067527876678) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 8560081961807954444302) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431759) (lf 1134993976845107230) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094124061) (lf 1135017069743407162) (lf 4094124061) (lf 4094124061)) (node (lf 140202699579551) (lf 6493947543058389352456) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517145063587) (lf 1144037463741677664) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557105825) (lf 1153019920025387016) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 8190993956846249820172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244301) (lf 8707863086577828479002) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 8781442900588476366880) (lf 286739)) (node (lf 15503532199) (lf 126454038577176) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 999897532962947084) (lf 1630279) (lf 1630279)) (node (lf 1621353597059760168) (lf 6493947545257412608012) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1171595) (lf 3277149) (lf 9445624775231123537968) (lf 1171595)) (node (lf 61026184060943) (lf 136352327729216) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 1112492472791433248) (lf 5839167571) (lf 5839167571)) (node (lf 17248936169) (lf 8781695091172493295628) (lf 17248936169) (lf 17248936169))) (node (node (lf 120409073901723) (lf 12886040640) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 1135017067730141212) (lf 1368215) (lf 1368215)) (node (lf 68725718605909) (lf 1062971569863491678) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 103364428267546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104910) (lf 878307492533633076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472861) (lf 1117015866312949856) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321697) (lf 8191093033839028895752) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841377) (lf 127558247841886) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597603) (lf 3391797) (lf 8707863089876363362336) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 138548935098396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15570903176) (lf 1071955127135223822) (lf 15570903176) (lf 15570903176)) (node (lf 136904835670185) (lf 8560009903114404757516) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783713206178758790) (lf 3309929) (lf 8781541995173441486908) (lf 783713206178758790)) (node (lf 1071953480082833550) (lf 125358687682646) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14765695186) (lf 1044925280483172388) (lf 14765695186) (lf 14765695186)) (node (lf 2056437) (lf 130851414065166) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569869) (lf 17046790270) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 8264979106917989695528) (lf 12416622761) (lf 12416622761)) (node (lf 123709890928797) (lf 8559919828922833928200) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 127554087092256) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357631641) (lf 963877535526600768) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 9372081019704308629600) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652128) (lf 8560181037701221892104) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249067233) (lf 7305649328194964455450) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 8117414159328276348964) (lf 2617319431)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925339) (lf 2023504) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 8117360102938608271372) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429659287) (lf 3424633) (lf 8781650087062056714310) (lf 14429659287)) (node (lf 483379) (lf 8264979098121896673304) (lf 483379) (lf 483379)) (node (lf 8120885333) (lf 1062947930162167856) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 6936714440123032567822) (lf 8389599349) (lf 8389599349))) (node (node (lf 990895282853224602) (lf 1008892087766876188) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 855787295844221082) (lf 1008916279371497518) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451359) (lf 90169080578056) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067049149) (lf 11811815472) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 846751500763291656) (lf 70922862567457) (lf 70922862567457)) (node (lf 107598678076773038304280612) (lf 8707908112678497615880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227907) (lf 8117459189826991996954) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496369373188) (lf 3260747) (lf 9445723847825856102436) (lf 1188963496369373188)) (node (lf 499725) (lf 123157382692916) (lf 499725) (lf 499725)) (node (lf 7449862223) (lf 738675004706947098) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 990868890010124300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165338640520) (lf 3277185) (lf 8560289170271767347292) (lf 101165338640520)) (node (lf 1098979476296319140) (lf 8264925057125391384604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 1071965570347876403) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 8781496933888400261134) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 878300894658461736) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977629) (lf 8412670166292385923136) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 8117261021547782684680) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 120959567364166) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229469349) (lf 1135043454868357240) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 9395658764) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777123) (lf 9445372553860781031436) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162383) (lf 6493992592248802672672) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 8560136014899087638560) (lf 1204357)) (node (lf 15503581351) (lf 86871887822876) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 1044912087350706188) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016103) (lf 8117261023746805940236) (lf 16712016103) (lf 16712016103))) (node (node (lf 85771370446980) (lf 3244383) (lf 1062946276331094064) (lf 85771370446980)) (node (lf 61026049777679) (lf 15034024032) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698586323) (lf 1112518861070893088) (lf 14698586323) (lf 14698586323)) (node (lf 15906709681) (lf 9445804899425009385484) (lf 15906709681) (lf 15906709681))) (node (node (lf 8043618171440365453450) (lf 14228217940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515577) (lf 9298167905236374257692) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1062977067421630568) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 122056126218266) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749213) (lf 1008913530995081268) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401697948) (lf 1117019164847833190) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 792708306576998408) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 129757942218856) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8781695102167609573408) (lf 2483101701)) (node (lf 92919941079177) (lf 13423067166) (lf 92919941079177) (lf 92919941079177)) (node (lf 181426532859982) (lf 10738393120) (lf 181426532859982) (lf 181426532859982)) (node (lf 7315742819) (lf 6493992581253686394892) (lf 7315742819) (lf 7315742819))) (node (node (lf 7600842271574514024582) (lf 3162479) (lf 8781713131959281877052) (lf 7600842271574514024582)) (node (lf 3288719401) (lf 126458870415456) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 1071946878650048548) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 7305604285601620901902) (lf 2056439) (lf 2056439))) (node (node (lf 88521223397517) (lf 109964250251288) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 9371810772940340330536) (lf 12953526425) (lf 12953526425)) (node (lf 139103053652125) (lf 78074452492296) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889492541) (lf 96768029491236) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954585) (lf 1035935129564659776) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 135800692301860) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 999873890375827464) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751841) (lf 6936768489915630878746) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 891802891542118436) (lf 4764852231)) (node (lf 8560118009301034107016) (lf 136350717116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 14899634270) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517284) (lf 8781442889593360089100) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429708439) (lf 3187075) (lf 9445804931310846591046) (lf 14429708439)) (node (lf 1532083) (lf 1135017067461705752) (lf 1532083) (lf 1532083)) (node (lf 8120885273) (lf 990895278289027123) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 8191093037137563779086) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 7084387492795500675124) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 9127460872) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 129754184122416) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15235080355) (lf 1135024766928781398) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241696) (lf 98415418146824) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705812644005) (lf 78074720927756) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 1044919782925271066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370119) (lf 3211601) (lf 8781713118765142343716) (lf 110511187370119)) (node (lf 3288637453) (lf 105565599039546) (lf 3288637453) (lf 3288637453)) (node (lf 16040714439) (lf 891797393312735258) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538181550126) (lf 1071933684510752780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 32437673631771) (lf 10470121500) (lf 8707908158857985982556) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 7084360458003596869660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 127555362160720) (lf 8255135771) (lf 8255135771)) (node (lf 991351) (lf 8191345238716696985614) (lf 991351) (lf 991351))) (node (node (lf 105014166282383) (lf 1008898684836642856) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094074909) (lf 9298167925027583557696) (lf 4094074909) (lf 4094074909)) (node (lf 6510338141) (lf 6493974564656153624584) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985951) (lf 140750776959046) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1026919682362613922) (lf 1144052853146370172) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9445602264933595545776) (lf 806234502648332300) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608413863) (lf 96766418878476) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326223) (lf 8117306070738196004896) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 999887084515360800) (lf 1204359)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 1071933685114978316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 8781343810401557757964) (lf 16712016101) (lf 16712016101))) (node (node (lf 918820095354028164) (lf 3391845) (lf 8781641067768174051376) (lf 918820095354028164)) (node (lf 131403519221927) (lf 16913072252) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569875) (lf 846766893926080548) (lf 14698569875) (lf 14698569875)) (node (lf 130857723297968) (lf 96766553096206) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 33537319477275) (lf 15033524320) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 8264898036627138740254) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861148) (lf 5682227753418909384712) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980599019) (lf 140747824168986) (lf 16980599019) (lf 16980599019))) (node (node (lf 53330676293663) (lf 878307492936286266) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 9150548947436481200212) (lf 1564735) (lf 1564735)) (node (lf 141302345490653) (lf 8707655911099364409352) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926620958785) (lf 6051252716781923729434) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 303109) (lf 3359035) (lf 9445804910420125663264) (lf 303109)) (node (lf 101716705222821) (lf 125354929586206) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925325) (lf 12013928496) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 8117306059743079727116) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 3482023) (lf 1071965570347958342) (lf 14161240211)) (node (lf 1369129474381430824) (lf 126459138850916) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 118211661586583) (lf 990890336124108848) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 6493974567954688507918) (lf 2056419) (lf 2056419))) (node (node (lf 121506572230797) (lf 756690508633669660) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 1035937876733116456) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811278492) (lf 6493893499862860808200) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 114852675792889672658419772) (lf 120957285662756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123708011454621) (lf 1135014321366990912) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 135805658841139) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8191345235418162102280) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 8191147086930162090010) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 8781541981979301953572) (lf 11208302727)) (node (lf 1342130966965370914) (lf 102266258800686) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695823) (lf 15838576691) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8781496932788888633356) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910025) (lf 3416479) (lf 1153042459476590672) (lf 1677910025)) (node (lf 11363716799950966136882) (lf 9150539907251877609496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120967193) (lf 1071960072789655603) (lf 8120967193) (lf 8120967193)) (node (lf 7852433461) (lf 7305703364793423233038) (lf 7852433461) (lf 7852433461))) (node (node (lf 34636831121423) (lf 109964250300446) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311931) (lf 1135017069340753972) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 129751499767816) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 12617121852) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3557105701) (lf 1117015865977405536) (lf 3557105701) (lf 3557105701)) (node (lf 141300197744817) (lf 999897532694511624) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099005867797004452) (lf 6936615359831718608908) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227913) (lf 8707854079378573721626) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 8117414165925346115632) (lf 110512261243017)) (node (lf 7315267597) (lf 125356808634426) (lf 7315267597) (lf 7315267597)) (node (lf 16040714383) (lf 990890334647713818) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 8707854071681992327180) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404368998033204142098) (lf 11275427880) (lf 9445804943405474496604) (lf 10404368998033204142098)) (node (lf 1515671) (lf 7084387479601361141788) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 135805658841168) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 9445723835731228196878) (lf 2040055) (lf 2040055))) (node (node (lf 105014032031887) (lf 1135014319756378152) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 9372081002112122585152) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338129) (lf 8707583853505326350344) (lf 6510338129) (lf 6510338129)) (node (lf 140203773386943) (lf 15838576720) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1026919682362613892) (lf 95667712540696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445602263833815416992) (lf 846775145632071692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394278) (lf 120955675049996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 8781388857392947822624) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 8191147090228696973344) (lf 286725)) (node (lf 11342766243) (lf 116558433779736) (lf 11342766243) (lf 11342766243)) (node (lf 21743960068) (lf 990890333708189708) (lf 21743960068) (lf 21743960068)) (node (lf 57731273498665) (lf 140746884644876) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 900812294652502150) (lf 3178845) (lf 8560181059691454447664) (lf 900812294652502150)) (node (lf 3288719375) (lf 13423345728) (lf 3288719375) (lf 3288719375)) (node (lf 184724396580942) (lf 738678307805233184) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960233) (lf 8781650055176219508748) (lf 16040960233) (lf 16040960233))) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564839) (lf 9371810766343270563868) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 1071977669606621276) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 87971265249306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7010483411371519295630) (lf 1116999921649516590) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021021) (lf 1135023667752697940) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329633) (lf 7305649318299359805448) (lf 70925010329633) (lf 70925010329633)) (node (lf 9408965512754617893054) (lf 129757136912476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3457327) (lf 8707854082677108604960) (lf 1597579)) (node (lf 57727112224777) (lf 123155772080156) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839325832) (lf 1112485874513608718) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712016073) (lf 720652911562194956) (lf 16712016073) (lf 16712016073))) (node (node (lf 1216014783430770703) (lf 3457383) (lf 8117459208518689669180) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 136353669906516) (lf 131404458745999) (lf 131404458745999)) (node (lf 761941) (lf 990882084149420068) (lf 761941) (lf 761941)) (node (lf 1007715) (lf 122055320911886) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477261) (lf 16644595832) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639529) (lf 8264952085320225423400) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 630578719991365640) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 10738073632) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756967207516225564) (lf 1144021520219095098) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341791) (lf 9150593984532266614870) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095008) (lf 8781496930589865377800) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002361) (lf 8560009910810986151962) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1105927) (lf 3375425) (lf 8707655926492527198244) (lf 1105927)) (node (lf 101716705222793) (lf 105564391079976) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695883) (lf 13289021510) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 9445471633052583362572) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893331) (lf 3539315) (lf 9445723866517553774662) (lf 10268893331)) (node (lf 105564995961000) (lf 139654889193596) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553853078) (lf 1044931877552939056) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 8781370833098833657870) (lf 1728691) (lf 1728691))) (node (node (lf 121508719730829) (lf 878307490923020316) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 9298167911833444024360) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 9445372551661757775880) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 140748495257636) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079196) (lf 123158725681248) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738222010401) (lf 12013600776) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047258149) (lf 8707863076682223829000) (lf 7047258149) (lf 7047258149)) (node (lf 9482770506747171569856) (lf 8117414153830718210074) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 8191345250811324891172) (lf 13355901063)) (node (lf 499749) (lf 102266661453876) (lf 499749) (lf 499749)) (node (lf 6375989319) (lf 15973376110) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 3408255) (lf 1071986461069115472) (lf 101715631349897)) (node (lf 846777897163571364) (lf 6641539521041959993372) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376104027) (lf 999907980940656710) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 8707655914397899292686) (lf 16980549861) (lf 16980549861))) (node (node (lf 86441664369572614550798358) (lf 1144001176099864606) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107771) (lf 8412670162993851039802) (lf 8389107771) (lf 8389107771)) (node (lf 9371954918371161194702) (lf 6936669400828223897608) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 130854501072956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130211) (lf 1135032463510175844) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728433) (lf 639588116323221516) (lf 141300197728433) (lf 141300197728433)) (node (lf 61029808365639) (lf 8559928838321111941132) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260685) (lf 9445732849527552720922) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1161947396767268868) (lf 3277089) (lf 7305757417884556427296) (lf 1161947396767268868)) (node (lf 11745419427) (lf 136349643374616) (lf 11745419427) (lf 11745419427)) (node (lf 1468229559387799623) (lf 1112511163147206668) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1621361843598295080) (lf 6936669403027247153164) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1269899) (lf 3342685) (lf 990888681219424304) (lf 1269899)) (node (lf 3154436111) (lf 138551351017536) (lf 3154436111) (lf 3154436111)) (node (lf 6107603027) (lf 87966299349024) (lf 6107603027) (lf 6107603027)) (node (lf 16040927409) (lf 9445777877827245113356) (lf 16040927409) (lf 16040927409))) (node (node (lf 6862900449933387776138) (lf 13087801408) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023591) (lf 8265096193911231774748) (lf 2023591) (lf 2023591)) (node (lf 51133398294557) (lf 1112518865231642718) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 108861986488346) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 109964250480692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 1144037464077221984) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 8707601867903835865096) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 129757271130206) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8781650066171335786528) (lf 7158066364012550996100)) (node (lf 89464347826474012186542088) (lf 139648446742556) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 745551) (lf 12013748250) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 8707583855704349605900) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927828394254614662) (lf 3195245) (lf 8560280145480326545468) (lf 927828394254614662)) (node (lf 1071961176731410574) (lf 136353804124246) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16376307922) (lf 1044933530847346724) (lf 16376307922) (lf 16376307922)) (node (lf 2007267) (lf 140747018862606) (lf 2007267) (lf 2007267))) (node (node (lf 10478020867438799962124) (lf 17047249022) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12416622745) (lf 8265006128515753967656) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218701) (lf 8707493781512778776584) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072701) (lf 129753110380576) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910173) (lf 1008911878976176192) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 135798813253640) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 8707754990291166740488) (lf 1859683) (lf 1859683)) (node (lf 17249067201) (lf 738675006653104154) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 8560136017098110894116) (lf 4764803079)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1794187) (lf 14764703795) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 8191147079233580695564) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3449251) (lf 9445732873716808532038) (lf 10671546515)) (node (lf 417827) (lf 954873082366558232) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 1062946277069520944) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 7305649321597894688782) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414157133615939724) (lf 1116978478823964700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126004373065261234) (lf 1026930677881012270) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 96766150443016) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 120958090969136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 303139) (lf 138551888470140) (lf 303139) (lf 303139)) (node (lf 70922862469153) (lf 846775145363636232) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108474425509) (lf 8781713103371979554824) (lf 128108474425509) (lf 128108474425509)) (node (lf 3252619) (lf 8191246166121964421146) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972292462395396) (lf 3293515) (lf 8707863092075386617892) (lf 1188972292462395396)) (node (lf 892989) (lf 126455917625396) (lf 892989) (lf 892989)) (node (lf 6375989263) (lf 806234503587856410) (lf 6375989263) (lf 6375989263)) (node (lf 13503584176538450182222) (lf 999876089399083020) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 828750302635278472) (lf 3309953) (lf 8707863122861712195676) (lf 828750302635278472)) (node (lf 1098981675319574692) (lf 9150368772665060474908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087635) (lf 120958292295760) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 8117459183229922230286) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606352326811) (lf 864783496760524840) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 9150539929242110165056) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 8707556831907562078216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 127556637229126) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125905424130181) (lf 1135043458626453624) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695649) (lf 12013633548) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608643271) (lf 84671790792716) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211535) (lf 6936714450018637217824) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 8707709967489032486944) (lf 1335429)) (node (lf 8486285992611741450374) (lf 92369446043676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 1062947927746248716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257865) (lf 8191048000041778364428) (lf 15638257865) (lf 15638257865))) (node (node (lf 918820095354028164) (lf 3277151) (lf 8191345257408394657840) (lf 918820095354028164)) (node (lf 61027123585039) (lf 15302459492) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916691) (lf 1071944679626792992) (lf 14295916691) (lf 14295916691)) (node (lf 17248919729) (lf 84671925010446) (lf 17248919729) (lf 17248919729))) (node (node (lf 8043618172539877081226) (lf 14228676692) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 9371954881531346681884) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 1153049056546455603) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833435) (lf 127553684439066) (lf 8523833435) (lf 8523833435))) (node (node (lf 53328528793629) (lf 1026927929504596020) (lf 53328528793629) (lf 53328528793629)) (node (lf 1135012671898730652) (lf 1144050658216755320) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6510223393) (lf 8117360100739585015816) (lf 6510223393) (lf 6510223393)) (node (lf 70926889590881) (lf 130857453863016) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 73733) (lf 3408183) (lf 9445777888822361391136) (lf 73733)) (node (lf 128104447402149) (lf 116558836432926) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695949) (lf 12013830180) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 6936714439023520940044) (lf 8255283307) (lf 8255283307))) (node (node (lf 10109185075051814371347) (lf 3211631) (lf 990900775847329862) (lf 10109185075051814371347)) (node (lf 4362477615) (lf 136354475212896) (lf 4362477615) (lf 4362477615)) (node (lf 6376054855) (lf 1112519960850972708) (lf 6376054855) (lf 6376054855)) (node (lf 2023651) (lf 8707556835206096961550) (lf 2023651) (lf 2023651))) (node (node (lf 103914654638235) (lf 954870333587488792) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711688377) (lf 954873083440300072) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344076) (lf 5682236760618164142088) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889361469) (lf 103365099356196) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 135802974158899) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 1044909887320621064) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 7305703371390492999706) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8117459195324550135844) (lf 4765048839)) (node (lf 483375) (lf 138549740404776) (lf 483375) (lf 483375)) (node (lf 14832738445) (lf 15570108467) (lf 14832738445) (lf 14832738445)) (node (lf 15906726117) (lf 7305757406889440149516) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642887) (lf 3219847) (lf 999920069864292432) (lf 14429642887)) (node (lf 1466531) (lf 7896161310237346398232) (lf 1466531) (lf 1466531)) (node (lf 8120967253) (lf 999902477677985843) (lf 8120967253) (lf 8120967253)) (node (lf 8389566517) (lf 8707601871202370748430) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 837756401438113822) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 900822192135553076) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424395685918) (lf 120955406614536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527069) (lf 130853695766576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1017911383462019235) (lf 1144031966183538774) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691421873) (lf 74774777298952) (lf 106115691421873) (lf 106115691421873)) (node (lf 134706081079461) (lf 5903597691702104670220) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 1062934181703188506) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325701) (lf 3244369) (lf 9445795905419894161444) (lf 92919001325701)) (node (lf 7315267621) (lf 13423296570) (lf 7315267621) (lf 7315267621)) (node (lf 13893165199) (lf 84667764465690) (lf 13893165199) (lf 13893165199)) (node (lf 16040943847) (lf 1152998479011381260) (lf 16040943847) (lf 16040943847))) (node (node (lf 50029859676187) (lf 13087506460) (lf 8781695135152958406748) (lf 50029859676187)) (node (lf 1515699) (lf 900818891990007836) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 129754385449040) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 8560280120191559106574) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389107765) (lf 9371954901322555981888) (lf 8389107765) (lf 8389107765)) (node (lf 53332690051153) (lf 6936696422425988169736) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358887647) (lf 14764703824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1026913085091496068) (lf 1144052856904466556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9445602264933595545760) (lf 738667312688955404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 103363488743436) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391763) (lf 8191093047033168429088) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1062937480238071840) (lf 1335431)) (node (lf 57727112241161) (lf 105563585773596) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 1153019920293822476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 9445426597056309575692) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 3457381) (lf 8560289146082511536176) (lf 1171471)) (node (lf 105015240155279) (lf 17047289982) (lf 105015240155279) (lf 105015240155279)) (node (lf 8043744303020015894674) (lf 846775147242684452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753462198448) (lf 103363622961166) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 51129505521691) (lf 15033983072) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543145) (lf 6862999530218191224862) (lf 4362543145) (lf 4362543145)) (node (lf 12839492372788973043740) (lf 5903588682303826657288) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599003) (lf 90170691190816) (lf 16980599003) (lf 16980599003))) (node (node (lf 35736342732825) (lf 109964250529850) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 8412724220483030745172) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212065) (lf 8781442887394336833544) (lf 123710025212065) (lf 123710025212065)) (node (lf 14167680482238421467232) (lf 6493974574551758274586) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 7305703376888051138596) (lf 9463472261)) (node (lf 97318121808009) (lf 136350046027806) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679499) (lf 11812134960) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 8191093036038052151308) (lf 909419) (lf 909419))) (node (node (lf 945853788618670227) (lf 3359091) (lf 8191345269503022563398) (lf 945853788618670227)) (node (lf 106114751783081) (lf 136354743648356) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976533143) (lf 1112510066051481648) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 6936696425724523053070) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730843) (lf 878300893853155356) (lf 121508719730843) (lf 121508719730843)) (node (lf 9150449853405299277976) (lf 1117002670025932840) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298154428528259072156) (lf 6936615357632695353352) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 114852675792889672658288700) (lf 122056797306916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454617) (lf 1144019867797536832) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 630578718045208584) (lf 12819226783) (lf 12819226783)) (node (lf 7047258211) (lf 8560280116893024223240) (lf 7047258211) (lf 7047258211)) (node (lf 17249018081) (lf 8560081968405024210970) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 9445624768634053771300) (lf 13355786375)) (node (lf 401445) (lf 13423198254) (lf 401445) (lf 401445)) (node (lf 5436465223) (lf 15839158380) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 891789697402585100) (lf 15906676941) (lf 15906676941))) (node (node (lf 31338296188937) (lf 3441021) (lf 1044957166320730192) (lf 31338296188937)) (node (lf 11363716797751741530148) (lf 8265105198911463276568) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 108857020432435) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980582645) (lf 792711605111881742) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165839) (lf 954870333990141982) (lf 52229017165839) (lf 52229017165839)) (node (lf 4094124085) (lf 8412670159695316156468) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 120958896275516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6778331173) (lf 1135030260728823904) (lf 6778331173) (lf 6778331173)) (node (lf 141300197744801) (lf 1062947927477813256) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 7305550241306580729868) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326217) (lf 8781641055673546145818) (lf 3326217) (lf 3326217)))) (node (node (node (lf 756688309476966532) (lf 3195219) (lf 8707709976285125509168) (lf 756688309476966532)) (node (lf 4093943821) (lf 126456320278586) (lf 4093943821) (lf 4093943821)) (node (lf 1071978770998018190) (lf 1112511164086730778) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718415) (lf 8781641047976964751372) (lf 17114718415) (lf 17114718415))) (node (node (lf 10404369013426501156891) (lf 13087604776) (lf 8781713150650979549278) (lf 10404369013426501156891)) (node (lf 2023609) (lf 900822190524940316) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 140746078945331) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 8560289127390813863950) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076303) (lf 864786795295408174) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187741) (lf 1008922878186094676) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838175) (lf 8781370829800298774536) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106334) (lf 15972810832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 891811141905858572) (lf 1630403) (lf 1630403)) (node (lf 9076843046387410583718) (lf 122055186694156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375389) (lf 9445471644047699640352) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 8560081971703559094304) (lf 155655)) (node (lf 11745435815) (lf 123155503644696) (lf 11745435815) (lf 11745435815)) (node (lf 21744091140) (lf 990868891822161932) (lf 21744091140) (lf 21744091140)) (node (lf 66527500754985) (lf 5903651734897633214476) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 900812294652502148) (lf 3195229) (lf 8707755012281399296048) (lf 900812294652502148)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (node (lf 184724396580942) (lf 792721503333777440) (lf 184724396580942) (lf 184724396580942)) (node (lf 17248936173) (lf 9445732841830971326476) (lf 17248936173) (lf 17248936173))) (node (node (lf 102814874558611) (lf 12483387450) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564823) (lf 1035937875927810076) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 1153042459476590643) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 90170288537626) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191075032088930599054) (lf 1135014320159031342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138589) (lf 1035945575461994582) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321745) (lf 738665111048454152) (lf 6510321745) (lf 6510321745)) (node (lf 2105473) (lf 130856648556636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3309873) (lf 9445723845626832846880) (lf 1335443)) (node (lf 57727649128457) (lf 125354795368476) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556839325832) (lf 78070694699022) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712016041) (lf 8117288045344570212364) (lf 16712016041) (lf 16712016041))) (node (node (lf 96217938911367) (lf 3539303) (lf 8191246184813662093372) (lf 96217938911367)) (node (lf 855780697969049742) (lf 138552693194836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 958549) (lf 999889283538378788) (lf 958549) (lf 958549)) (node (lf 111830139851395718072385586) (lf 127552879132686) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521677) (lf 16912572540) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639513) (lf 8412526037910170271784) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928845) (lf 8117197971152999383048) (lf 123709890928845) (lf 123709890928845)) (node (lf 16846250171) (lf 120957017227296) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756967207516225560) (lf 109964250579008) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 9298276029010826690656) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564941984) (lf 891787498379329544) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067261) (lf 8707583863400931000346) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 8781442902787499622436) (lf 1006706695)) (node (lf 128104984289417) (lf 13423149096) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794243) (lf 655411) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 7305703363693911605260) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3252619) (lf 8560289158177139441734) (lf 10671562903)) (node (lf 1466419) (lf 900805697581842456) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1044933531652653104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 9445453619753585475598) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 846764701413228684) (lf 954848892238331932) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001528627387) (lf 9298275998224501112872) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701855) (lf 84671522357256) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 103365904662576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453079192) (lf 125357748936804) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221944865) (lf 738665109102297096) (lf 35738221944865) (lf 35738221944865)) (node (lf 7852630117) (lf 8781650052977196253192) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 8560136011600552755226) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 8707854084876131860516) (lf 13356032135)) (node (lf 303117) (lf 105565196386356) (lf 303117) (lf 303117)) (node (lf 7449731143) (lf 16577839214) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 8781541968785162420236) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 87971199107208) (lf 3441023) (lf 1153051255569743952) (lf 87971199107208)) (node (lf 9002857885867424759972) (lf 900812294920142876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241869907) (lf 1062958375723958342) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 8781442890692871716878) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521357615255) (lf 1144021518340046878) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860061) (lf 9150539925943575281722) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265145767599913156766) (lf 7305604282303086018568) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 140750105870396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229436579) (lf 1117019164512288870) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728417) (lf 806222408020246540) (lf 141300197728417) (lf 141300197728417)) (node (lf 108203214782563847118798886) (lf 8707502790911056789516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293453) (lf 9445777885523826507802) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 8117414157129253093408) (lf 1106053)) (node (lf 15503515811) (lf 138548666662936) (lf 15503515811) (lf 15503515811)) (node (lf 1468220762757849094) (lf 1044912086343639052) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15638257893) (lf 7305604284502109274124) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 3162463) (lf 999895880608383024) (lf 1155085)) (node (lf 4228243471) (lf 139650862661696) (lf 4228243471) (lf 4228243471)) (node (lf 12470404365078758055954) (lf 1044923081459916832) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 17248936113) (lf 8781713105571002810380) (lf 17248936113) (lf 17248936113))) (node (node (lf 8043492070650799079562) (lf 1638539) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023575) (lf 8412724189696705167388) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 1071978764487606323) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 10335420442) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1318945) (lf 954870335466537012) (lf 1318945) (lf 1318945)) (node (lf 864795044787683484) (lf 1035953272043389028) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 53332555735073) (lf 8781388844198808289288) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808609) (lf 130856782774366) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3473717) (lf 9445732852826087604256) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 92369580261406) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876623) (lf 10737836064) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 8781370831999322030092) (lf 1925227) (lf 1925227))) (node (node (lf 927837190347636870) (lf 3244397) (lf 8781641074365243818044) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 139652339056726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 1112516662316040228) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 6051225688587089690638) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020239958042) (lf 878287699444989976) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622837) (lf 8412580081105698816040) (lf 16711622837) (lf 16711622837)) (node (lf 123709890863261) (lf 8781280757807751200776) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727732019293) (lf 130852622024736) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863954589) (lf 1008913531800387648) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 2023475) (lf 12953575611) (lf 12953575611)) (node (lf 6913040483) (lf 8781541966586139164680) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 8191093043734633545754) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 8707709969688055742500) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 125355600674856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1925259) (lf 14765416540) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 8560081960708442816524) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14429642899) (lf 3473785) (lf 8781695123058330501190) (lf 14429642899)) (node (lf 417811) (lf 1008916277895102488) (lf 417811) (lf 417811)) (node (lf 8120967255) (lf 1071955129416925232) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 738668409583337486) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282651873420) (lf 1134992877333479452) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9224227824150620029082) (lf 9150539919346505515054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 103363220307976) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 122057602613296) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11208532131) (lf 963886881576763476) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 891811141637423112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681061) (lf 9445795890026731372552) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 8707755000186771390490) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972293469052934) (lf 3342667) (lf 8781650068370359042084) (lf 1188972293469052934)) (node (lf 892941) (lf 138550545711156) (lf 892941) (lf 892941)) (node (lf 7449731087) (lf 792718204798894106) (lf 7449731087) (lf 7449731087)) (node (lf 13503516619794991923246) (lf 1044912086343876620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101165808427144) (lf 10201686040) (lf 8781650099156684619868) (lf 101165808427144)) (node (lf 466995) (lf 9297942725255005323292) (lf 466995) (lf 466995)) (node (lf 8255168603) (lf 122052099571763) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 8191246159524894654478) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362575901) (lf 8412724209487914467392) (lf 4362575901) (lf 4362575901)) (node (lf 9371950412022486253726) (lf 8781343808202534502408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 129755660517446) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229436549) (lf 1144050654123114616) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 9396215820) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777095) (lf 87970325725196) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 8781496943784004911136) (lf 1597573)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1112518859728715788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257833) (lf 8559982881516640485388) (lf 15638257833) (lf 15638257833))) (node (node (lf 112159649513604) (lf 3318163) (lf 8560280138883256778800) (lf 112159649513604)) (node (lf 91277957943850287122137102) (lf 15436677222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 806241101328810020) (lf 14698602707) (lf 14698602707)) (node (lf 17248886961) (lf 87970459942926) (lf 17248886961) (lf 17248886961))) (node (node (lf 1286173) (lf 14362435670) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 9372062967922403770396) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 5239505895649074839560) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 129752707727386) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342749209) (lf 1135014320561684532) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135011022429913244) (lf 8265105231896812109908) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8657838113) (lf 8191147077034557440008) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590849) (lf 130857722298476) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 8781713116566119088160) (lf 2483134469)) (node (lf 97318121824393) (lf 117658348077086) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 16577232932) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 7305649320498383061004) (lf 893035) (lf 893035))) (node (node (lf 10403111059) (lf 3285391) (lf 999907975236288582) (lf 10403111059)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631495) (lf 1153019921904435236) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 9445426598155821203470) (lf 2023635) (lf 2023635))) (node (node (lf 121506840682651) (lf 1134990678310223896) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416524441) (lf 1008916278968844328) (lf 12416524441) (lf 12416524441)) (node (lf 8265136760400524181660) (lf 5903597689503081414664) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727329366109) (lf 108862657576996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677893785) (lf 1116999922857476160) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 16576544819) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1062924286098538504) (lf 15504007331) (lf 15504007331)) (node (lf 17249050849) (lf 792718202181648410) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8191246171619522560036) (lf 9597689991)) (node (lf 876591) (lf 139649252048936) (lf 876591) (lf 876591)) (node (lf 15906480269) (lf 15570722920) (lf 15906480269) (lf 15906480269)) (node (lf 16980484331) (lf 8117414146134136815628) (lf 16980484331) (lf 16980484331))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 1044956066809086032) (lf 7895918115861830975622)) (node (lf 1466515) (lf 8265096191712208519192) (lf 1466515) (lf 1466515)) (node (lf 6510256153) (lf 1044938474622779443) (lf 6510256153) (lf 6510256153)) (node (lf 7852564565) (lf 8781388847497343172622) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165851) (lf 864777999202385950) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 122054918258696) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527037) (lf 140749300564016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1351717) (lf 1026943873429831776) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 990866690986631176) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008067021611234) (lf 6051171644292049518604) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178761) (lf 1153006175592775706) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3260753) (lf 9445804912619148918820) (lf 110511187370117)) (node (lf 4094042125) (lf 116560715481146) (lf 4094042125) (lf 4094042125)) (node (lf 16040845519) (lf 98416626106394) (lf 16040845519) (lf 16040845519)) (node (lf 17114718443) (lf 8191345237617185357836) (lf 17114718443) (lf 17114718443))) (node (node (lf 50031738740763) (lf 10604339230) (lf 9445777921807710224476) (lf 50031738740763)) (node (lf 1564857) (lf 8264952078723155656732) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 130849266335795) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 8707854072781503954958) (lf 974951) (lf 974951))) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 9298276011418640646208) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 8117288043145546956808) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 14898937936) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8412526037914533249156) (lf 85772107743256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 806241099718197260) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 108861046964236) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 8560027928508030550048) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1071944679627030560) (lf 1597575)) (node (lf 26940786647049) (lf 13423050780) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 9529876494) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241449) (lf 6051252709085342334988) (lf 15638241449) (lf 15638241449))) (node (node (lf 1215997190170861574) (lf 3359079) (lf 8707863098672456384560) (lf 1215997190170861574)) (node (lf 131404458762415) (lf 117661971955796) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 891811143516471332) (lf 1744981) (lf 1744981)) (node (lf 140753462165680) (lf 108861181181966) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 33537051025421) (lf 15302418532) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543129) (lf 1117002669354844190) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 6493884492663606050824) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980598971) (lf 96767761055776) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293661) (lf 1135009370007896122) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592303) (lf 9150593983432754987092) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490593) (lf 7305757404690416893960) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421270592) (lf 6936696432321592819738) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 792723699739787300) (lf 11074084997)) (node (lf 128104984289445) (lf 138549069316126) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695939) (lf 16577331248) (lf 1695939) (lf 1695939)) (node (lf 1007723) (lf 8560027917512914272268) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 3391859) (lf 8560280150977884684358) (lf 1237015)) (node (lf 11879702697) (lf 136354877866086) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951430) (lf 999897535378866224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 8117288046444081840142) (lf 2056371) (lf 2056371))) (node (node (lf 103914654638221) (lf 837755301926486044) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 9150539916047970631720) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 8559928836122088685576) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672121417788) (lf 127554355527716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 864779649745649816) (lf 1144021520621748288) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 806221308240166920) (lf 17114325167) (lf 17114325167)) (node (lf 7315693667) (lf 8707854069482969071624) (lf 7315693667) (lf 7315693667)) (node (lf 17249018049) (lf 8707655920994969059354) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 990882084149657636) (lf 10134610055)) (node (lf 499761) (lf 116559910174766) (lf 499761) (lf 499761)) (node (lf 6376005711) (lf 15838666860) (lf 6376005711) (lf 6376005711)) (node (lf 16980484301) (lf 8117459182130410602508) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797321) (lf 3539325) (lf 1062971565098647632) (lf 2214797321)) (node (lf 103916265447589) (lf 9150548914451132366872) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549304248956272664) (lf 108863664291910) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 8117360104038119899150) (lf 16712114405) (lf 16712114405))) (node (node (lf 52228882915343) (lf 1008893187278503966) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504349) (lf 954873084648259642) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 140746616209416) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 122058407919676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 55528894308389) (lf 1135030264486920288) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 1071931485487259656) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008067021611172) (lf 639588118269378572) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178765) (lf 9445723842328297963546) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900803497552822404) (lf 3211609) (lf 891809488611885104) (lf 900803497552822404)) (node (lf 7315365925) (lf 136351925076026) (lf 7315365925) (lf 7315365925)) (node (lf 184724396580942) (lf 1062947928685772826) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718383) (lf 9445723834631716569100) (lf 17114718383) (lf 17114718383))) (node (node (lf 10404369013426366930962) (lf 11678081070) (lf 9445804944504986124382) (lf 10404369013426366930962)) (node (lf 1564851) (lf 9297996768450533867548) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 140749501890640) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 8781650056275731136526) (lf 2023655) (lf 2023655))) (node (node (lf 122608365592731) (lf 878307492130979886) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472891) (lf 1026937276695609428) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338081) (lf 9445453616455050592264) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099734106302) (lf 17180917840) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154452519) (lf 102264782405656) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 1112497969007476748) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 6936768493214165762080) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p35277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x666045818f011a066447b83b3030a034c2688916804b0ccc01280e895bb14ec7054025804a008c0088019088a032c56e51bb829a063c48d890b2376068442288ef0f83031c074414d8f82053448547c1a39a063c3e083f9075e467c8f3c8ff04aa241a8f1c3f9060e03a28f0c9230f1224aa3e0d1cd1eae0cd419987c123ba248c4778789125615648edc4d3122d1f063e088f6a33f022c1d8919ea39b05343e1890a9c17023404491e31c16049c7dc4955859603cc1a148e185960d0a3e0c14d031e023404581870ab6238448b890b07661f040c28923018e134c47748e1831e053418f890a908b023404583d185f60bdc0c2431f811a022c8e6414d831e05347ab878d063e4674495431fa3c223da0cec39d074625544188964829b1e1c8f091db031e0234044808b11ee46740c3854112561bd438891e507461dbc47788e1033a0c7c47188f3108a05341aa83d0a3cb02340c7808b018e061417b80e8a3c7046408e8e4aa3c3476c1e1818f011a02240a98149234d476e8ed91e10b363d5c0cb878d0f2e24ac49186fd2296189448751e1a3b6477e47b91dd811a022c8ee8fbb02aa3b828eec08d0116055c0ae8eb0a3b7063c046808b233a061c2cd8f570f1a24aa4dad1851369476637d83390e11475e278815f01f5475618383f8a3a706ec1fb51d1894a1012427c8d5109d473e3709160a39b0ecc1fc82fb030947163fb87dea29b00e48e280908c5718ac8a651cb89b623ba8e4c0d3238f124426151c5880a1fa44218856a3870ef4153830b0309470642e88c70fdd46fe44788d310e1464e04591929093212442588dea37b063c04680250046004400c8445011646ec0c385630782061456e891b034223ba8ddc8f70336246a0cbc8f7032e23ba416c8cd105946e6471883a926f27740d08936a36f0ef415351b58a62469e47991a711ed46ce046808b011238a4703815f1ba917f630b85fca3630ad447f48479216248c3c8892a8bfb082c2fe43cf908e0f3a8d7c3b1235b081c15e82a6a3571bec3118708a337078461a51978df60ce436e86270e11462e372918aa32b0cc41da82c307e52b868ca8ae0a24308ac1799121102145460b282f322a2200a8cad195232d20c61dd919a8fa71f4c41842db85920b6a8d4c6fd0e321df28d3c193121545ce29881bb22e54696168838906521ba41745173811a02248b951a382be3c128d0c9270f2e242a40ac8bb1029467e1fc82f9054d4676046808b0aba061a8cdc08d23330b4c3928352a32f26f43cd89e09197233446542ed85a20bb28cac78f0f2226b28c9c67f055545ee04682d322f5464638c875ea31f0b4419482e8a31b0464785518b8cb61d7a8c4c0891fda09ac70f5187905623228c2d18513ba1e5c4d651858f2a1e6c4dc5183818e062e1e08184830f061c183818aa3033c2c0908f5ca2ff1ba43b0517d8b62175a8bdc3af0695229645d88a4917b1bec371832f0e111f563ea88bd0d4d45e62d885fc9057236c41551778e4a1e02419c7d510660bca8bac2130cf617fa4d1c1271e0926264c48255134545ce1c5814ca2e31afc188516f8dda0baa8b6c12102323c9a8b5c2d30dfa1c9436342e785a20b9a175c2d105d527be13382691ca127ae4f589ef0f1a26d28b4d04504de38ca8b3c79913d545960ee822a913f227c4718810855b1c643bf42ab85560c141565163839e08528b0c4910959457e27d810e8ecf05ac0b3811305a60d34359831085cb0b4417247638ece1aac3b1514985a61c7c1a84adf8df61b7c56f4b3385a60d2a356c6fb22bd177e37d91488bb31bfc10785b70bf50fee2ec86ad0bbd03be2528ea281cf03bc17d80e687ef0fec17b83f696632ccc596878f1661457e19c86e10e19457617b8305049d456e37585d68f5f1ebc1da8780a2b30cdc12843eb866606c407643db87d60f6c18848ab90aa182c3e7c7cf1155455e04484570082025a457c8af10a3231c42851558662094418283f2a2a70cd43874823909e235443f4297852e0bcc4119151919a20da20cc3fd0831453e37d914d86721c3a570c9ef13b21e4c4da467786620cdc0e344b18e0219dc22884970abe1c8c26083070f0112ae25586af0961209635586bd09511dc637a83ab0ee20a5c47488bb1049094e10585fe849b093417c825295bf0ce43864add818e03142b3844d00592b6e56e8adb15be1324570514b86761c3a8a4c33b0e192b7656a8add09962b5a56ac4cf09aa2b528a3c08b015d451610985b10bf5450e36f8706a283034c2b183c109821af43c0513f811602b4057808100fe034c1de8337222144f62e08035080d1f363f187cd10a2101a89dc8b7111544e62e4803b080d207e3e7881ea26f1904228513589fa1b1a899c7550d8d206e46a881aa2630a2c0515113a226206a897c50108a144b601d821f2257013403651298dba1c2a893c01d002a091c0405125810201fc19b824aa2470ccc1fc485991a62162414c2f3105244864718832a23f08f4040511d80a6028a88dc243010144663ef911791a61faa88ac0e306211fde46987f6a22723543f651118dfe082c188510f87761c941a7510d88f602ca0f6c1e503da00b2885c20b0bf52b6626a84db099e2b6230cc20b0c32104c2fe4b99862a0b240f0836905b12b6656c8b992213032c260510780ca1072882c5af0bcd2b2618a831f1591) (ReplayFast.packedGroup 6 0x22422a814123c91fa601c87e8a45b00c43f447dd90861f723f4c0910fd2210c43d8482810f091c042c085001e021a915c7390a3548a602690d483f701347d141f383f600540f940af8116018415180aea42305e418851ff89ee1b1a8f8d1f108ca119c870424984920c427d0cfa1024a48427d0ce25023e3e823fcc8d50ff1403e01f824303f53f16045850102fa47fa706cfc51c46383408e8e569f8b403c08c81271f89403e80781211f3d1f8646a87e0a44f0ffc2285225879a3d9a887c2d3221d222e44588b710a547fe087801b01592d263918780968f2d1c5a2878f169120668ff8818a44716ec0fb434f85a60ee41a752218fc223543ec8fa381be01aa703ce07024a046c0948e129c0f3e8c09581231c0d3e8e713811f1f45487e09d8184a43b2a3c543878f151516462c8851aa43716ec20348a3919a228a90cc1c503820ccc1f95213801e484a90bc4910d8d22fe45f86a6a42b00740fa5213803a07c2402c8991009484608d8e10a41f162c28c520d818e0cda905c0df00dd482621684a50912481e28c9205910e21ca901c49f0a7901c61f8830701d501be038800100dd4806252914c87d7031c1f551c98e0247228ffc8d3109947f610382a8869b0b4c1a651f988aa02248fc51fb80ae451a8fcc1410131211627a8844a3ef015c01e8080901f210c40751c78e02471a8fac6490c8e1b1a058c08b016147ce1e381a4a3e347bc85d846b216d47be230845f2195464627a91bd232215aa83dc59f20f547b63bd856aa3d700fc0728241010d47a638f834ca3cf100436351e5807a02528f1c5c1080d478642187e8901b22dc406488791aa221a261c7010985477e045919d001e02b28eec87323b7165424451cd8ae212228e5c4f50ad546f627a87752379470e27a91bd8b3615aa8ddc59909111d7e373875ea33f02248cf51b58252146a8d6c08b233d469e2c98488a33f015c056519d88aa022c8c9c1410129461621c843523071c0437e8564a2ef0c0436185faa2e700d42e28225115722ac20351678cbe0e62894c14303914356018806c8ff722dc3fd507b8eea15aa7d9c5871bc10fb6153868287bb0f741f683109f3b10dc21e8e0b85ae0b540164add8b0e165481149f381ca01fa4f5c5871ced209e44b8826937b05d42b349b990f62234240842d0a3125964b289b50af6161c87849b592ca436c2b990e292cb15f42c9858921a9026e010801308ae026a222c3fd22220c4420c841b040a1114238802d0932130219bc08100fe0cdc074496382de05cc188496184024412458c58f091115b644b88b08ad315b4220856892bf033c26049578dfa0eec8bb47818dfa1e0249fc2d1065a0ba20ccc2d30331245e4f5891713721e244de49178f221e5c4f948ef80d61fae3f588d30fad238e4da918522ce2762456c2fb05ee0632437d1a1124521162ce853a907721bc219483180721ff624087db880a1c2e4278872869712041a1c7e9108621ea0ccc3b90695065e37d870a832b065404681991eae249c3ed81bb036a065c47988f706aa0f841eb88450a120d0c48382d310620d4c49586b30d561e243858922868700941658713074a03cc1a1883b11c61ff4097484591e602347a685151226211448380f31e11211604682d3104a0d4a3edc92703323d5c48d878b125620c48c991e68c571bec31547b3918e1f6a3d4c9230f2a246a387c6fb066a1894387438b8df61c3a18fc37906ca24fa0ccc19507ce45ec4938907032e0e2c0d688f70f7e248c18f81988717246c493844d087a14ec479851306ce41ea18fc3e7032e246c8bd890701e623cc0db91ca8333249c04683651f65065e8bd8907011a06ec0da88f311ee0d9c0798fb2832b06543e18f57233e065c1fc83af23cd065e0ca8197066a4784493419790620ed48ce819711ed0656012808b1d7602347ce819502be40140cc8831076a065e012808d1f3a022471080230022022c483834101e63ffc479838704aa099c47f8feb235a07c20cac02501163aec04688f7030e0c7c49b81990eea23fc148900a804b00944938195032e063c1c587a907ed06560ca8197031e22b43d987a9908a065c0c787a90332245a456c845004a113421e8add129d21160128927032a065c0c787bb0f670c7c47b4195832e063c8ee87b311e606540c88e0b123623bc2cd833323c51ece8ee8197004a1ecc0c78199124e0e2c3d483f68f67065c0129173124d066622684450ad606642b247ab91aa22b20cbc7ab032e1ecc0c7808d011611340c384450aca034c422891b1216068407488ee8f6700944938957032e02340c7808b030e156c42287ab12be3d5c3d9892323b623ba4afc787108e1bec8944957a3ca065a49bc08d0116470a0cbc7ab004a24dc4ab8197236a26e20cbcf57004a1134222895f23ba15bc49587910e02065c49191cd124d257e4b289630f22258437d91cd032d255e49b8f570f561134222856b23ba257c4ab879312c924de3d5844d088a46ec0c7808d0112245c8d3859b02911eae012818f011a022c8de87a70f5626e44ee819b126e460c4b151bd831e46f48ce8025124e46d60c791b50b5546f67ab8597237a26b28e6c33b225146ee2b589168333023404583b301a606120a6c3b50f5a0fe2012c14d123646ec012819911dd009648b91bb029a063c0124917831e0234045818723bd)) (q (ReplayFast.packedGroup 6 0x494a98fc18103060c4291dc3bd24754c7601f8057223d49c60fd804d08ca12d4938531b82f611440898727069912e625c849ca63312dc24e531783ce00b298ac8410d4d4c4e0ab84f101f54c4623d80aca61f017c0308310a4b7119c92d521182f64842986d1e90add4c2e00e81f6a61320cc408822ea5eb0ff497a530782a60282982c06706214c0e236815d01414466050911901214c06320912f811a44ba97fc3b911754bf619680ec8f9b1f34048510588e6441297dc03d01294be622b92f78082025297ac64124894bce22b8098a5a31b8c968528b807e4a2a978c6e305d14b9e25a92e6a5df11b40af80a4869f1c7c1a752ed82ea11e48d652eb88f602bc4b191aca5d3168429d524f88f6493a973c4670bc61032972c6450c861b1a96bc45325ad4b8e0f881f50baa0ba2970c85d11114b7e25a840ea267114c228853b0c8a44ca96ed1ff0d8e191422852db8c7a20e296cc83911214b5e331874f0d3d4b562fd86c109814a662339298a5a7085c03652c588da4b12968c32f032d4b3e1268a46a59b009c0fa52cb865e0ba2924c031044a4a7492490d4a593140c36352c79142225c2e552278eaa1d1c8ff92270d8d4b160af80a0a587445c95b52c188f6467a95fd07b00f94af61dd87250f094aee2d885faa573172c44e8866a56f0a1488e52b588de4ace14891eea56302b402f8310a55f124426052ad8d26176a934c46f24d14aae3fd8432a5531a4c21052a78dde24fa952c4eb01fd44560729114a54712f406b527989ca49e28f0d1e101214a8694f8404a533171494c529f90b2213294ec5c5080d4a6e0ee8406a533101c2f1884d10b2104294bc703173d4a562a8889510bd4a4e3738760a52321643eb528f90a24742946c04101254a2e121807ca513125405e52878eea1592942c729069d4a0e06680d100594a0688b80a0a4ff05ac089834d11761af493ec6ab24f712b429e52798ae61462897c477225d49de02e802ca4eb18dc41c5273a492101a938c7d710b2103a937c435012949b64428518a4d748dc03e4821904220ea934c047226117360e885cc916722cc45052678d7a130a932c1cf0059498e27580fca4c317dc8b148d38a02234a92fc8b90cdd239e3fa88e6a4bb13ac41a525b8bc6104292cc41124af19bc45c8860a4a700fc9295255808e01aa929c23d00f949460188090a49f0a848a3524d80721012919c4b51f8948b602380a0a4130a8405845eb88e6105a2e6c5cd0bd616e28f8c2a108f602c28f7c047014547b623a8063016547a639283bb069946f6145911ca357057c8eb9191800e028289fc631051619c2882c5ef083141ee11b824506213f16029840e95ab11d403180ac92c3445c05148ed806248ca3b3c08d0ecd23ae23b91908cfb015c89f44b18cfa12c246dc5872411236622e922c91ab117424148d388ee41ea466c47723d9231e37b8960918b09744f748c38dde12b2460c4db15a922fe37b91048bd31bdc2f445e78dee179a382c6f30e091dbe37a876e8edb1bd43b642d985920b6216ec2c905b922ee16991e8916f212c8f8489988f23f12425c45d23dd210e23b91bc9083212c42048179096205a3fac8cd0fe91f4642187d09043210c41047f390861fca247c8d5091d20e646a8838801b235400648019132200244ec8bb113922ce46d88be816b236c05a489b91b6236244bc8db11351ffe46d87fe911f225c4764883916e23aa440c8b711051f2e46387ca90fb231c440485d918e217241ac8d310691f1e46987c690db234c459486b91a6223a353c8c50d4d21a646186a690cf2304353448f90fa123a219c86b0865219643484329073219c219483790da10ca41ac86508650bce41c82f28feb20dc17947c9906a0bca05ac7f5016900363e4800c8fa31f4400647cb8f9600323e3c7c70019465e046808b030d465609980950872043a88ec46922391c3e3df870e8bfb1bfc2fe495f8932257a156c6fd05590ce619c91aaa2eb1bfc8ba51798dfe45e28bbc7ad23291ebe37e87aea2bf02348af51418dfa45028a5c6fb2295450e37d9142a2a71bec8a951458dfe4512129c6ff04a504460468110821b02340864113811a044a08ac08d022910761fe841c882b0ff420a40ab811602aa886c08b221902ce04580b2a20f0ff4883477d8dfa1df2564c32115910d4e169835286a30b4c1a847858dfa1e123bfc6fd0efd043e046810e893b0ffc24e409981120262049c08901251c3637d870c8e131bec38447078df61c1a3c1c6fd0f0502f616b80bc85d30b4417445f98dfe17e25ccc6d91731442e37f910a8bf71bfc2fd45ff8dfe17fa20dc3fd0835105e1fe84168b7310042dc41d585aa075230cc7010c3102b604580ac812f022404b409581120252884c701221112fe38084be898f1c0426344c18e021302262c701098902be23d80ae8d731ae48bb4adf8f62465a0cec3a10339188e3118adea497127c29b4895916e2252306c7030c19492642787d8a48f08fc0fa524588e611428ffc4f923fd490e25a8433081e219c46a885aa48310d42208536a47f0a648b1523d811605a48af81c5003602dc1ec83e9015648ee14c83109173225c45c52398ed619c24dec47909ea16744de523780b2016c1885193811211548c952358c6219c2919d0d500d648c61919120a45f11dc27a859d0acd227e44f822aa3cb) (q (ReplayFast.packedGroup 6 0xae47c381a908aa045c04a5495807a024c04b811708aa5252444c889292721442014c6798ce380ca498f9704d209b47a18f65251a051408b949591b63e1aa49c4631d5611747b88c671c06117ca438ad502ea3cbc216915727fa115c7a194890132099408b8f6527f64d6c7c34c6798ce523aa48d1c50121319e22e8f7108c63aac031845f290e116c6328c6704d63d9456a914702ea06040be8f2f24763c6415f82df023207cc2dd87cca91f099c7a1537789ea166c9bb548d82ea2b52a45c17d15a952266a984611ab9521e7bb84611f1d4c160329304912f04ec44b5485a3561f7aa41c76b0cd952060638566890f164c243547f89ea11c42b2547d8766062417d83f4a8f70a14051524587fa4912a3cc04708c648b43f5943ca8ef04649f5547580c611d420b547386660fd2a38c0cb0985288e5148a210996288aa37c04708c64e9e9d3806a957f18243028abea8db16540d1546b94521354512546988224dd4241546782a64432a32c45d28c716542405461804e07daa2fc58309014c2e985807ca8bb0d64533545b88d23f12a2cc4630901515e0af922ca8ab1d543a68f98a8a7180c54b54518eb61d642eb544f87821e0aa26c455028a02529b3c4c326ce1302193c6f3064e03043fa544b80f618a42145449898223025a9c36f06e60d8c5a95447808e4e8403654458af61202a21c4c1083951060a18394a4e700d4939943c818b0324062802ca87f1c2c240543d806a01aaa1dc463014523be231804711de028aa1cc1430ea614e2a1bc871090546ae3fb911708da46aaa1ac7fb10ed1f3601c87cca867014c9e95431819e00b2a17ca97148e181c54c542d8bea1072a15c6ff0dfa1a0aa14c6ef05d5509e066802c9c7f38fc2e48e88a84b1c445c8873d11362392a11d1172843118c0524b6384e63ac21bbc37706be2d8aa0fc57b283b117c243541b88c6120aa0cc70b09054cee241870b08052e96367933a973f1f4c46f4b9ba372235a5cbc03315b7011c03648c195b623045cb84d1099a2e7a5cbcb9b09ae2e92460c4d91182134c5cb54178c62118441a5281808e4a043ef541582a612cc2aa5413a70e1212a08c1530acd503e01e807ea81b21cc241540b894a145aa04c4e508be20e2a03c4eb023a083aa02c463245914fe02984108a7314e421c853ea8070ef415454018b0e1202994c28b26514fc63f0911727e202429ffc039275d4ff601e93e8a7f7051404c53f9826e457a95fd115257d4fde23d91aca7eb222c28e53f3880a222c28c527fa4fe043a476c031008e47bc05090d500d60ea406082b303fe23b29f8c00101414fbe026840e8ffb161c25287fca7db04849f5c039012149be01e926f23f54fa622b8096a7cf11ec8fd53e583e207d430d88bca7c719ec10985fa8f5f1c642ac87aea7c31404088471d805a382c10683108e371c6c38e84508edb0eac3b653df8c0622fa9eec00f003a07e29edc2a502e602c2882c41f00ba44129ecc455028214da9ebc71711c12e4e0318475228d2e46388876c8f4f1e9c1df867f05590e8e3c683a307a52e3e33c8782967b1aa435b84ac96770e3449f4b39971e2cf459d860316712e3e5c886090c0e2e3a5c8cb930c0a2e429eac87509054f4e23184832716028a9e8c7190f014f3e0af84f1107602829e6c4f508ee11429e5c46109054f2602693c7a4b64f169ba88d4a787049c9b99380a783163423f53bf8082025a417c815105d4ef611588130b954eee0ba81c6a47b04dc91e50a789ea429a44bc4fb0a6d204e44b8812a773112c29b53b78b364a1a9dac595274e3e8a9d9d3b106864e029d8c031275f049c04853ad8f6607ea9d5c45d275316540fd93a7a6f612029d2c14125e54e8e27d8112a50f11dc94353a1a5021f5a9cfc4332276145a9ced1a503e54e6e3e587e2a73311e40ba80aca72f1394995539582ea07129c9c6c10c954e469408870a71f163c0aa938d88c64e14240538b8fe621ea9c4c4eb270f20d4438538590e2445c916538382aa02829c0c58f09014dfe438847ea6fb23549bdc7dd10f51f2600680b50f914dae9b58410a6f3099c79a53778e9e14d2806c46320194dd642e8874a6e70d0c0485371a40a147a853c4790acd41e62758838a01b117422f8461201a42ac83c8ee9214e4dbe0ba91f0a6db47c4150896307d208ec162536b8c0a44aa9b4c59b0a754d9e2388418a6cb0cb40745363806a47429b0c84f080920ee3f9883aa4bf497c41b535f800e3e8a955d2ab01fd4d763968662a6b700d4252820f111610129acc46725b54d5e91d9355830202b29a9c03b0b9210229a8c63710694d3e029846901414d362d28a38a6972174432534990a644ec1075347841e221444487f710a203ec0018404a68b1fcc9815343a33e0ef48fd534188f2060c8cf533f8516029297fc11325fe043a33ec47500ba106433e8416a26311bc898533d88aa04ec04a533b86361c1299cc29122394cde18582a890332064203531ba636457a99ac63d04b54cce29d85370dce1c6c36353318e4a0eec3bf532f88f205f48cf532d91361cea995d13b08654ca60aa846f014a19bc45c87f0a41b483403f520f8992103a2dbc1552459083e252920e83ab083c2db81d4a64f034c2624823880a208c26e424984720922936c7f724d94c962358834a47702b491d9146a647049c900532180ae) (ReplayFast.packedGroup 6 0x2992ad4c8732b4d54ce8c38c62a37f10bc8df43a38f1a0e8a9e7c46d279d21268d4884890c71b44a9943d38f2e0f4a234c46910c5520e2359482ab4f11749c053c188c24f0294cc03b2531569601a8fa28d9f0c6c36754c389d6530aa90d1432a4154262cf9508a46711a491955a380764a72ad0c03325394a8e03292a2816b0b3c05a4ba587662e92a5cc03f297114fe234853e8e2f0e9c38b542d88e650b2a1cc5a128714fee22a93faa7af0e9c9eb53db88f64f6a469c16d11a5231e30288c6a9ff1154a7f5517870e545aa14c32d28512cee3748b3aab3f032c8e345cd8c8e17324afc70112bd0ce636f8338ab3b00e440e881f10a21f9c20493eb2407045c901559b8ae214ea562c4632b2d2a3e5618a8f0f2e2b12accccdd2b2f563c241559585d207caac9c4fb24895646ac08c74ab1f1c2c203558d88c6164c418558b8b76198aac4c74f08a614eaac3c59528b156163ad956aab07560c16582cd188e098461c868918c64f2c439881b05224cd2ac1c26f18b55606203957f8e164f2aabec68918c5142e2858652aaf713942a855798a0613028dfc4e50aea19a4a0e91bf0aa555de42d925aaaeb04849f691c5059e0b2c952539b859e0b3401c939b27d554a601f9528aae705ac1ec81c4aae300e4ab7c4630ff9492e926924b27d51f4623182cf059a011c01a84830fa221eaa1ec04d287955b622e9498aad713ec09e853caad31184a1f929caacf04d41a2816b021955960b68501026a043a88fc03f223d22ae2f188aaaac752fc188556188c65002aafc0390ff955762309462aab7115404b5559a82e4dfaaabc10f088202b293cc4a524f155562918450a8bf117ca2f55538966137aaa8c4e50a351cf63ea88d70e79553e22891e787fe479aaa6d3370311552e0a980aca637004c00b931aaa9300d43fe535d8a3618bc9ae5547885a1202269ca0709a62aa2aa2c6e10e0d550e27284651069550643a9462aa7f013496f553d844a00cca64538588c64e149c0489788aa225a942c10b2509474642791d0aa77118c9c0553988da0282a9bc491097d51ce2729324a30f015c9274ba5836251ca293c52709551b3e3679187174954d622b8094a5570d0431e92aaa4cb0ff40339264a5bf119496f48498f06255c1da839487471c4442483a29f3f3e7c0af90109c1b1c4c39e4e079c0e3832a99c3710ca21ceaa98c6cd0c121c1619287049d23099c1348e90aa5f0234044808b2a5d0b6e36a82da87a70c84365835b0e260f4c424c8490e751b3e36782d8aa5f375c0aa8e08aa5b050c3b7552b80460044a94c23d03e9549e36e8706905b20b416d5525877e1e0aa91c3b706a55486011801125a2453c0fb551f8eb60e62940c46325024942a8ec8b910f212123b7c7530a751c5e38b876eaa371bbc8b0551986561bb40f582ea8e1b1b8c38643f587660fd2386c32f0e190b9e19786e305cd24de49b88feaa2f1bbc8c7551590a22192a89c3fd07fe51c2a88c91d123600b2038c333036e01c28cac1690266465404a801b2a1f10d4056550d8e062ad2a85c6e10bbd54263bb81770ad5541e54c914b229e0212a82c62b229601f2a81c03f05be09040f85501807a52eaa7fc14525ed53f603f862900f953ee2318047044e4352a7cc2350be6458aa7bc873279553d63ac86c6a9e713f42b254f1868a0aa2a77c063005953b6a3d94eba22e50daa2bc46d28ad53a636391f508024f32a73c4490d05539643a91daa98f0134a6388d4a3bf11e48ef54e38f7207228efc17523bd538619682e4a967018c43c94b3117210c433654df80ba0202a6ec05324b549be02b926f035602aaa6dc63d24b94816902851aa9b31124016415985422e4a027c04f02b202829d0c6e3127d01ae9d0806aa9af011c018848310e621c443a87e1222e1ecc92880a100d6045c0a980d9038553560078092a6db02bc9b654d38ed62a7290ac00f2429534645c8670a4af119c92b9498a99f017420c54cd8b6217e2a65c7031531532623180470906531e9bd806ca1ab120c9bd90d4a45323549bd9228852f0e7c14b529185222972895c04d22564a4492d54c580ae091411b8963015544a61f19128a9870d0409180fea983115409d92fa813f05540d28809100e1fe488b80a5013e10b400380faa97f02dc0b3810ea97b0cac17254bb827e024aa5cc233039e07c2a41c63d290552de2ea85cf0d8d52d623c80aca96711d443c8871117221ac2a9854f02a612cc059841d0506178433954b1835e2b52a0ec575283923be14888eea95f0f9c1f1869ea95b0cb407554ab8b5e17a29b5c03510e621c443a884f10b21ecc9b58406a95311842424fc588d23f12a53c59501be51baa52c6310c764ae28f1d41923c54d160fa81f303a20b8c3634863a466014c9a28862a94713ac08e80faa45704a42bc84e52455528601a8404a93f48348cf4fc590b2445c0298fc5014212cca08549d808e23b40ee90d4a493011c924549b88a6112c32b853ca93301342084c6798ce3df2925c1172495525e05681c700be01841ee549581a61302a44c16915a9478628d91e11119521e28084b701761272633cc671eaa521c1308e02a90f5254a448c671eaa117ca43845d1ee2118c755948d1e5e165406f94970912010443a8f430f66087c0375497806a165406f848910e621d443d884f0f66203c202806f094a)))) (q (q (ReplayFast.packedGroup 6 0x7b65c9842503020ee405880ab08860e0c9ee4181859629d2068c03904521a4c34480a71726042c1628217175a02a411d823101160b1c188805f0156451c0a980d102de05e42218c2f0eb631ca085c0a9014e2e4c3448693058e00e416183d507be0f8c6818c2f19a22ebc055914708b6110c2dd94cd190233f48b18179176e0c42054c6930452029c5c984250d2a1a241658039196607b42dd80a9058a094c8ae810b031e323403080ab273205a43c181811506296c3358a7c821745745c981ed0b7630bc08582f900c22b945eb410b85960b241278cd506562992054c2290d261a240538b9303da16ec1ea83df07c6340c61784430f4e01848a340a78d2a1a243498229057e0a6414e82c100720a0c085871f0b7620648a2865d0caa0b1c16582c9081202a4031847515aa10740538ca505be2992054c2cf05960b3401c8c510c7a096c40e87cb008a4e6445b8cfd2b3201345e840a781160b2405380a902de05a466e835305be1ca44828450881300e4141810b0e3e16ec40c8ca103da102456a835302a605a463587e7022e04841ca875b18991f9e63582cf059603e43fd87e524a2099c5e3471f82160b1c1658c2f0e3e07cc90a82df117a32543f38a7b148629cc53f8a830c121e4468a47e78706110c0568bb502d21acc1a9471f821630bc16582c9081206046554409826a05a456a81bf22ea10948a5942f18a906061a98c6b0e4e1c7caba866308a631e2085c28305960b3401c810b0b76196c32e8c630c7a096c40e881f10a21f9c2048091093e0464640956b191d042e1658cd703e6485416f8c6317b202b40a98d07188e042c50d8cf70729042e63181531a0e311c163838302162ec463a8311106e060457b410b98c6063c0854cd785960b2466a8cab94ca29ec52188bd03ba29fc3048caa99ab32cc16782cd0072335c67580ad0036011466a4ceb8592110c3ad8383070a323c50c4cd79966054c6838c6b19d6335a683c2cf059600e408c949101f1335e0c781030215334666b811919a12ebe163800f003a017c03081f105be2eba678c2df03e533563e5939b10ea045c08c81272b5a457c63c4c478072045c04887e110e656b40be813d15ed2f5e65987a700c2335c5eb80b317b311e4221875b15ed2f5e6598c6b19d605f41ca813d17b1042e0be810b19aa2bde01c8c8f01221f844398bd7188d2b9666b82c9196631ac6788d07016611e4221875b070a169c6478af715e6066c5724d0798d633ac6694cf187060e0422180b302fa042c5ec8cd588a633c25d7cbaf0621110e21a84430cc51e9e163803919661e9c1888d07022e3352683c05f19ae31ac0bc80b7016611040874c6b84ce31aa64ac6fd0f0611e45da481985960b3440c8c9499431aac35d85da9777018c56a8bb9994a10725dac963256107b66508cb281a30b1c164823103d60c4448280d1019a07b25d6cbad17722eec8958bb49a070b2c16495aa903318f440c4cf78eb6323a678c5a90a75337616392bb194a0c4420e8bad17722eec5db93c917693206ac88c80994b1c040698310994354cc6528bd119e208946504ca5807254cc5e88cf1225633725ecc039194a02443f0887317ae2f62675ccb300721d6c6528cd581221f8443993cb17b1334e1c88103073132ce1338cb299a301149cd43f586520fd264dc26719352f2e0a982cf059600e49478cd501221f7c3f087f710e603e4668846117964ecc1358cd2979709ac5e54bdf99d601345ef4cd199ee340c640817d283a343a652c12718f3099c6524c73859e0b2c01c8cd101221f7c3f087f710e603e463c8c752b4e31ca5ecc26719412f5e2308bd709024ecc2cc8d0697af2f64a0e8bd6a31711843f44c8f824e3132646c2c9191a0f8c162824f065629a2646cc8d191e320c64a8cef8b8a560266bc2cf059600e408c80910fbe1f843fb887301f24c4c0a980b308f2343c9e58cee99ab04940938cd299a3049c08c8c789887114c3ad81431089307e2f185812a3a520a436c86d10e12ece23592389093015c045907b00f2509a40cc81904b51e9e1338bb28453560c60f88490d261a54901822908ea11e494782f185e24f2c43c88b904d63d9c6688cd50bc6520a178c26b19ad0bbe09287e88453480c34a869300ae2124621806905620bbc17882cb059202b48a383bd057e0b0494788370e8e462c3d388bb14f629945418a4314e6077445e822914fe205c3c888d12a614a3e1358f5aa407461c4248c2699fb00e48e6959898a34a3c6754c2784d6336a424cc4308a6560c01c875b0d1221246318c272796560443985bb0fc2213c3318091080a112c90148498d2a1a243498c430eb6114c01c8c5108b6110c23a84790cc616ecacc928f239a33f4677876b0f9a045c42484211539473601c91cca51f33dc8e6d58f11a9314602b8c430eb60b1c16582cd007202b48a38283058255f441b8bb70c7a096c40f87e70122099c08b8ca107324c8416f80c7247520de141845305960b342308c510cc616ec31e825b103e5674271883698a30a0c22982cb059a18bc225825b103a207c42887e710f247349254c43ab06307c6268689251e318c23c84750c7a311c6218c512a874f2caa18870ab67560c60f55b1880e56be385941caa6700e4ac0528f80ae0b2c1668039228e54cc141863d04b64a3c40e55ada79631d2ad5c37f0712) (ReplayFast.packedGroup 6 0x15d46bc536989ea4da2aeac2631ab5574e218884f110e193e201864f0a2d57463bc872aa58f16ec20145e78b5e4b1c2f355cf806a4eaa3ffc84f294104c60988f4b04c61ffaae6c2691e714b6627892d90aa1572e00187f729451ffe0988f7a834303a403e413183424e5c09887ff04c63c7aae4c4eb282d571e2c384eb2ab1571625588c0a66f0c1c99b55bf80fe4a2c2104ff78b9217047fb55bda87e44e2a72c4a51e991ffe13194e504c656f43ff95bf0b2a3d2422e847f2b8721cc42795c1a2723ccaadfc24308f2343c01e85951e92117423f8873109e56fc2dd8403094a556c7a655bf81d20cb40f947ff884200f43ff55bd807a56e602b807f29fa1082ad5c0b7005951b6196861d03e5509e16882d503ed47ce22e845f210545d62c7909482633cb47a981a1272e56ac098803d23e601ec3ffc7ff22e947ce01e805729f904c60d0939723e6509c425803d2b56476c43d880f02621ffe21a80968263015c01e807d01b247dc3009343233e054c063946d03124e6c2d280f10346069c526861d0c2a18941e383cd15622acc55a85af0d9a54c446788c9113a1ffc2e595b50261509e8f992c102a6509cadc51f3a3e63d4aaddc46108ba4342a36c45525f6045ca3651f3a3e656e699795b708ba3dbaadbcf411f0a56d601d87fca65f00f4aad51f388f2467c0a9932f23e556ce2f1918cab5b18f433755ab8d3611ec2109174aa832144aa0559d91aa566638595a2a41b10849065593848208cc1885591a272214443a9464a833506489c5349818e0c42744c03b23c52a261318df294132f2c438424ba2721174a0c41a1a6923a24ac88f5308ea47ec02b83fd011600f4705867d083e564479683fb1f263d0401d82210b8a293c203807b040e092c198885114122a2443a81a10911564613182691e6555d6a1f84029d134d2423a80572aea38b47288e412afa3a24882841f1d1e1064ac1c4612796178443c88b9231955f601d85c526d6101aabad34904c63884719936b227155ae3859138aa6721cc427949fa27237c29a4d397293e4d247a95347894a13ac08e9346a693527c23a9175083e53949978f1f1ea23c242e095331e9a1294275811d2692100aa99c03f2ab553967a7941f0c6e21cc438940917963d34a608f08a93f11d48cf815304c6527c9978f2d23e716548ed887310f63c5c443880f23e6501c7c2549f84c611d48cf8153284e3cb2a17c70b283d509e2ca91db10f6203c8f985a509563e14a01c4a5154147ce22a94ff25f647cc7b1539b8b062b728f9c11723e54e5e9aa8df2a6d72144a72535584c638028c6c63d23194cd601381f0a64b50d407f5317823647ca152c183054a47b266bc47519ad1f9e23c817d0fce0452966c4eb25994b762e4891ea5a70a1c33852cd823a1462964d39724554436152818322194ac6275938124fb505c4385163827613ec29e45f18be2458a2a8c15709e2154291cc4fb0221174e2e986c6a4072b54a018b92a31b0a1c337517580ae00f4a4f516d88aa564a8aec1251e4940be0458057007e382a4d1d16d13463c4280cc1ef262d3f4600992cc9f370b4416a81f89b5f011496992149aff022c1fe806315aa2e4c22891450ac2107268ac1252319343e02f93549a0f1bf438081750add340e1358da499fb0ff4212891099ef0f8c1cc4ceb80c248ea66ec29d0161336e0318ad502de48ea66bc6ff0e02018c20e4cd588a6526c3314cd19e4e04ac7904cb3823e351a655c461090d32860b484fb026e457c088801b017632541a688bb24f9326e133826b20a1325614e81730155323e03c8084991b118422f90ee9913118422e8dae990315d42c68dc898f312946274c7588ba117c6d44c739afe16346bb4c6b88c2117480c4c67a07616048164c638aea163481748498dfe107203ccb93053a2b5423a918700ae091c122884900f2106420b86b901a64442424c245048e2e4c14e829915aa11d41fe918700ae022c705867d194a107437f85d9109131462108080989b114c96e4c4788ba30e6026936a984f09ac6d14bdfab1e517a5ecc2671fed2f5e1338f389797117c5e3c4f110692ede0f993dd057e451a5d8c4e50c7a4c925d7c04d24b52eb611d8cf095ef13ac2728fd095cb11e402b935681fb13c40ab80fc9507551c28d4a7d85a20b4c1cb4a7185ae0b4c0894a6d88c2319a52ccff302423e6a46dc5830b3243c241bc0ad02f248ea40ec47902fa02b240cc13702d21fee8af87e7803602b23e5c24100f91e9e28292c88e3f1f840854409880a0f5638584888777117c3fe40a7814e098461c4229887207b6225866283034ffc09387e110e6236c9c0410b90e65072068c70309c1029ead980a70d1203445c98c27251e118467e85bb0d2608a40688b93084a029c08581ed05ee06041dc80b10156110c9ee82f18dd20ba20f6c0a70d261a240688b93184e4a3c34a81ed01520bc20f6c693045203445c98425014e1a2416782cb059a00e41dd83d5251e4f2c53a887303da011400643d599b62f7c092939a877709ac64442c786960242127c42b083107b645d834d08861c9c059866308a62f2a085c26b193503460538689251e0a0c61382cb059a4f2c439881b266902a623c81750161029e0538b930d121a4c11482c9007202a408582c504a603440f685bb0cb607ac628839114b229b433583bb14e1)) (q (ReplayFast.packedGroup 6 0x3d6a14dc29b2cc559c61ef87c0acdf461c7a1566d884216ce9908ad51726031c14e80e92a060b7c1ef8bad0b66175c35586e519a659ae1a98390acd30b4416a81f0accf14ac255566590a221d4ac35663853e0c42b30d53b06870d0c9ff565fa20a3b32b2ec1271aa9596e09281271b4159661348ffaac170b44b055221a4420242b2bc0df00d5595603182310bee48fab29c73915055946b25941aac9f118c8f1564d827a3f448af45f180c217c2b25c46310e621c443a87e1222e1ecc928922d03224952b24c769243a1e443c98ab4ac8f04d40df4819903210d4650560197625802647c057192a461c23a8cd71726323c20c82990d724452623cc4711a956fe98e95bf0842038c4b156459f72590e45c887927952e863b58ba0915f22bcb1d564187c60b12415c4f124f90f3e41583ce927f11b441a451d8dda24fa219c43322761472b1fc23f007e537a20dc05d083558f698284bd083958ee3188652ac7317242e08f3e80d7011c035527da4fa4f2ab1bc2d105a60e3ab1ac46328364e2c052563382563e22b18c85110ea32aab17ce0b222958b61408f3eac5758ac0e4526185364982b15c0c7038958a622e955eac4f1e9c08a48b38e2a22cab12c49f0fb71f6c24154df883e537a935d11524d5588e439849f26c158860a981c2ac3f1f84427924a8b231cc42c8561d894a3c9ab0dc6f50dee19b2b0cc4fb027a14ea671ccd719c5585ead1870b295104c6b0b8f5304de04c2817d105208d258e02b87cb007e4bb41fe8cd7205e258ab08c435088211e492096110a7955462bc9550ac2f098409856158b3a472ab09c0570f964baab08c7530b5148e640a822a917704dc91c437f875e0dfc45d4bc788ca2f1aa48d21123d94c4e08c94912625583e20081d1005918ee31d84ef10694c4e08c93129f7311847dc560d8072478aa52c1430a7118e631c94a4ac170ca4188560988be43f2aacd1cd0b7607d288dc03f22354e5e08c8f2ca32b0104a5d4d639726084c9014c899ac64652098d6092ab204c40208c89272d555e252960a82633224098955929763d6caab9608ac174fd49b1560999123deab00c84d26c5571e2358bc6ab6f167427a88ccaab332246fc555784f23d2a9cbcf4b04ea3ce2845c47902ea02ca7dcc6310cdd3226098939719123ee4aab908b001e01046b193992c16117c78496011e65422e8458f4f2ba65562845d19d00d25234211955926c612942c3885310a244ec43a84ab16fa167c23f842d08ba145c398908aaab346747a6555784c63ee67dc800f00824e647c6845f23f256da9bfc4610ff93ee68ce8f851b0300d4af34d63801e004c0b481332aad343631e9388997718dc5e54c8982624e5c65d8d0d1f7232249bf8d9d1ac6003c02093991b0258246cb4d63a32a46746b195c71b294dfe1318d0ca583130c2b74fb9a5da00f48f2919504c63ee4ae98fbb214243b62c395c91fc53ee684a8c8d1f72426c2bd84f12ab13f8e230937e9a1b32ec6ad803d232a47949768d0d1fc615d422f847f10e22ec47cb4fe39fc643f427584610b0e18f4a094d0da1da43e47ed8c8d09e232fe31e9387283d32ee6868f53197632fc02082691b0132fe65d9195233a358c6ca84eb0b0e32fc0318d9108ba4f9a65fd3992ba6365a65dd3db015e00f402b92c102de32fc8f295d31975581e93a810a997732f465d91152c0e01f265fd2ed198632fc88a95bf2c1709a48214d0d84c63432b04d56b283d57f6a0f937525bd4f9eafe847e84934454124807c9a1b356c8f293e72582054c62e8d0d08be58242ba847f10e221acabd84b50966015c23d8f6f0cf61072686d2ed015e4f6c68691152b7e09748365609815e4f6c68091152b7e09748335607997a32ecac9826920813226230845f191252346e356058e021bf42b4560388ea106456a85f302e605bc12491150109580631b84f12a2a44e2affd5e10905574e2528587283e21ccae99408abfb49d443955fb82d24fe2afac875283d57ce37682e8abdb164c74355c3a54e0ba4374853892c7022c1fe847517262b540b989630e3a084cae0c95f083956fe02b87cb007e56fc03e83fd08ea335c56a8233205e05cc5da47cb807e03943e554e987620fca605cc0d1816258aa0cd2ed1bf904c60989418905b20b441e54199e964dae1318f7aa6b713ac9ad520b8f860fda463c3b50f0517be076833b153104c609893970bde29b490595ed118e4daca0c8feaa6d7570ca3148c7abda482cafc8d4d090621cc42793631e99227e01a91e281bb231c10080dd113d17beaf6920b0bde4dac78f51738bc245ca9b5d36b2b813ffe3a2874d29d117beaf980352bda482cafa85ef1ffe579c8014fffa9fe09b47ff45ef80c600d423d85ef096657e42ca80df29ca208aafcd4ff2bef09b47a355f5abe6482c78f95cf1e9157ce9058d4cabe3550489c55ef82ae13c42a955eda4163d4aaf5c4a5213117be20b841d0bde10aaaf4c5f7083903f608d834101f9579e25285870811579622f91e2abc7578446a520b84c6482aaf0c873109e528443a87b310e2216422e93ef099a50f2aedc84f26c5575601a845d0ff9482e79682632bb657548ed88750f663d0410f920aabbf07442dc55db84c6576aaeec68b0b55576eaea95db23b621cc42793631f090aee12b82baabb753fcaecc25f1ec5519e0229466abaf) (q (ReplayFast.packedGroup 6 0x22c9bc869318d529665eb8bbb0b4a29645d2829d230e4e6c13386950f062ae47a18f450ed63cf25ddd379174a1ad4349829d0532461c2108bbb0d2a16a252cc6b514b21a4c5ec8c8b08f2343c3499321230e10840748c371759322e23c823d007e59a4990918719162b94210832d03e630de32a865d1afd2f6652c8ba5047a1a4c01f966926420a7414c86b517b2108466b8ad5018e062461b831097b308f4349803f2cd24c8414e829900ae461c0458c8b08420ff423a8ad5018e0624188832d03e6451432a865d083a55e42284a599fe25a145d2829d05321ad40478057230e1a543498bd908f202b40be8c912d1e29640a485ab095658745864c9180ae11e4056817d230e022c635c75b09ea114c21083fd08a2190c32285fb06a610742ad84b70a6a12b435886ef194a0f7c1c84bd99fe25a145ec85a919222eee56a847508a658640c482fb06062eec8a285fb0b6a5a0a5eccff118d62f62648d68f095658745504c37975a0b7c199865b19a5307e21080e907fa0cb4228865503e52e9635a8b93174a307a1a1c3432b4d307e60f8057228e11e4220843508b602ac35a826f058a30dc64896a526413246137962b2d0e0f9424187e910e6049c2d487e1109e492cb494c378766015c8c3968b1922324c990826b018e0ccc80a831107ca48fc30a8698983f2e4c95486b497b33fc45ec82671ffa3fec7f78c1f1fe92e9612384208d6b5af45d286b5057e5af45d286b5263a32b4a628267186d32b61338c348d6b323c02b8c95263a461c042904f053217fc35a8caf222a099c656504f80ae02ac0d882c496730454087813506991ad635a91150d621b0c2ef8b38974b2e9415f904e995f099c657504fad7a4c741378039230e49248938bd704ce291c7a195810c121a54a8346b58d521ad437d8b398bb62ce25d2d6bd263a09bc02b9187228e2e4c8278ba504a62a5c85882672d7e3d0a858d31d224d2e9602b80ab010a0b148588695174942c602b80ab010a59c4162504f88f2116c01c96c12d0e1654549848110621694439849f0fc2024408b81252c2242c4827956921655b06818901d1ff240dc815857b2ad15afe2f18f36ac331d6cb0c56bda63a53d6137869324911d2e3a594f4a0b309bc82c568784de5a1a46dc58f11b545c60938f748d671acc8b85011a0223d6ab15c26f2c555a96063833301d15a761358d74991709ac645515ba2b61b0425656358b260342b15c26b2d3958862c480d0a72f58ac07541c383865a94b1a93972c415ade2528f84a72f09bc9cb8f2d024a3d8a9cbc26f272e045c7968f17024e3e141338f411ef609bc62e8c6108c608f401f84fb0072561c2ca88731062213c24f84070b765934a948bad1fa2073c089834907724d14652849cac6b070c7ca860104de58d43e6914d0b76171424f8c6118ba3d0411e92150f96494c13580e31ec65904252829b1f0a50e434c5635ad4a070c7ca826f1ef6045cb4b826f2c6a5aa2b55c51d03e158d611e826f18ba3184300803907c6590414194332c6a3dbc0a9805d037e07143e580e305361a64ab785a11f095a5e137924984ce3d020e1c26f1ef609bc92496a50386356cb288f2c8387070cb10c03901221f84439941b2945070e1378d5b2d56070ca51c26f1ef5070e08b826f0072070cab78f84838700e41f19621080e16ec231804704de5324a0d821710e221d488b87b3014249540a980d92c9a070c78b859d02be3e3296dc23b04620c42924cf9504de3aa46ad92491e8146460aa91912945449e1338f3e9f2b449cb4b96b70d123a9c7bc941b10e600e4427840500721f8404884631f2a3e0c28692daad2f449cb5b96bd00723de4a0d88730fc2024408b969704d63d82b5ed1271d4d5aee20384052d7316ec24f8cd4ad6f449c1378f92a24f1a4c893568584d65a12b5ac45d09011c7600392de84231c741088310ad67049c7ae537984d64de2b58c4a51ee95abeab78d54ad4f09ac6a7558d84d63a72a4ec2671d31449ea4e96a5224e09bc7968f7b08c659847c29587048e09bc01c887310e21f8442791170122101c09281190b763d8c78b82672b1a3d047cb964d220a054c9a78f6eab1b099c1488f412d4e0292893d49d2d4a09bc7bd826f007255bc7c282470d2e506c7cc887310e256342c9884f10b2101c2dd96af224e291ca9481dd1e815abe20f86251ede48cca2d8f8d0996167455a56ad81be3cb2a4ed49d2d495aae13796a984d63d8ab10c047109a215c42891170fba21d4b10549d84de3dec137803908c6506c439887110ea213c88b87b3293a101ab53c1532c9952766ad8c5b18be5272b52c26f1d5132066408dbb0b02370a3b3c767021d40467b385990b024042b51c44b0a795a862308efead3f04647ed569d84ce413ab4dc4fd0add29661338a58ad3340940908fa6ad2f00e4acd85bb15895a56428887528355a4e1339066ad23107c20b505984ce4162b47d68f0b1a099c7fe568f84ce3fcab46c70b28b15a2e1338ff887ab0f54203568990ae1f747d1568784ce418ab28c0392ca15a161338fecac4349542319459014203642b89620ab371d6c22996832cf6112c24f959b08115a0e3ad84530cc53fc61338ff0ad031adc254567f90e2121ab3ec875090d59ee3ad8cd4acf304947b2567782ba4d3ab3ac6971efd59ce264945aacc7049474e515da2ba) (ReplayFast.packedGroup 6 0x4ec98d48918e72147a411cbb1110a554238ec00125bd0f161e288e68aab119c3b5857d096a15522d9c11901221f84439945e8aa30e441c7875b0291131692e888488b70924973438b80fa0be43e0424990ba57d2122c0cb098908de25a81570aa213c408d889111261fe442e871d01f501e603c9321046e4a349df8435048a06ac8cf4237846e2f1a03cc0792cde08de02b823704920e2c94693bf264206aca87438b846e092401e94bb00f20e2c5728f40849308dc22d932101c6258c11e803f00ae32541248c510b662fc45f691148b6708f498e80570c2a48fa22dc07919d108de03c823708b63ce4122c2451045116e11b803d00f2015c22d8b1f0c62208c78e85b31e7a20747838595295221c4ae4955b1e7516cea2f887310e250242d948238716015c94693bf263a115441193bf086a4c848cf80c72686015c01e8437251a461c0458189020200b4b0785d926424c741c5805708421f0420e832d22122edc35785d6963f08dc03c838b00ae3d047968c6118ba4efc990823d086a11548cf8f85018e163c91d94a9065a21cc0f996b7109e4b1a411c81d2cda052a22dc46100f2015c122845b1e3a165423f887110463cf440e8f072b923cec9fd8ae584da3cd2411c6312ba616ceae38f3b29823c1a22dc24500f20e2c7a04245848e47dc01e805700fa4efc21a919f28da1f0211bc2491bf22c7c1c58079049208dc6f78df1263a1654122842104da16cc6fa42458506118423f8879117209245f88bed00f237c4990823d263a18c41228dfd28da2b92122cbb30d2e381211bc2370492015c8a384791bde37f4a2f887110d6302c02b914708f237f46f78583172637dc055815308c212d42aa86970ed6381211bc079049200fc6f8407984d2413402b8823192a116c01e808b046e0a6412283fd19ae01e46478c8b00f9091601e8057057e314211bc45b1046015c64a803d07162e4c0558c5102de091411b8bd8a09b116c411803d00ae32541c5824700fa0394071926f05322f666308c5d0621208e13488230716461c7cb482383ae2f644114d0f88f2343a70ac03b19dd208e411838b1ef60e2c7c98f2d19b31654b0b4c0b80ae2e4c90680aa9047075c4118bd9903e5732411c38b1ef6116c01e805707161184411881d1e5a3c5c31e8595012e115423f93891f09208e230845b007a015c123807d01b2537c01d838b1f1a3dbc7968595096a18f496c88231e2e5304b5b4bc7a30e09247014b1f87160924700481faafe44e222dc38b049209a4700438b8d260e2c5ec93fd049256fc6f8438ba7fa09248c38e0317b20e2c22d805702d20afc055445b8716091c03c824927fa2f64976918719b2214443a884d116e207c31e86951bda2f2caf6847e87174ff412491871c061a4c5ec838b235a05a497693fd0492116a40fce5d1cde39b4708863d178e2134ad1438ba7fa09248c38e0300ae2f64349824927fa4bb41c58299015605a422dccd91bf2213431e8ded179637f21c5c47500ae2f643498c510842021407180e50026110464a86b3071605a459c438b84924ff423a869319b2215440f88b9109a2f64210808501ca116c02b92ed039a302c05582830c7a1a5412d88350716385407b84f1163e3a043818e86981709249fe84750d2633644268bd90842021407292ed181637e431e8bcb1bd9405601f966897b340549fe824917b140569fe82491bf24ff412491871c060924349869527fa118466c8def10a2381443a8ff09c2b38745d98e149fe3166423f48ab8b8a22aa5eccbd91be13fbe271925e9aff163c2ba8e289a03101467bc4a51bf52f66349931d08422f645c94ce9849237c266cd5a31bfd30de230845f1d092966a7080848d6b396408d8e2a85c3049cb4f424985c2296435a826f0492108456a816f12c64922124cc3714b209241f182e10d6a09bc123841f058a3dec14c8ce919b2015c64a9321007e59a488a4ce999d258a46804cd9ad2658a482c4c3794b209241f182e10d6a461c0a1963719b2108466b847519b6039461b869899b3296412483e3048e0b1414c81432c6e0b8402b8c9504de49249908c61222932be06c84dc995b05bc4b1424985c2015c52c8c950d6a09bc6569321007e08f40718963084259a48278299049209ac66c4cad85c258aa648c26704d641325ebc1692c8d0b8652c86b50d26108456a816f12c62f5c52c86b50d26108466b8475230e015c9768ad502de324434a808b192a0ff45c982991916258c0b4937905c244a41338f4304ce3d1479d8f3d1956324e5d8887085c3335c23a8cdb07d20ff404594b10b461d6ca208cf706a60b8435e86bb1899324636286b92885322e03b962e98d714943314c3787de16840e44ba5a302047c0958f1094b330dc52c86b504de2e9421085b32d512e9652c826f1ef61ad46358c37264229645d2829d04de461cb548697191611e468780e90c3a2eb2645c7830b523e5c7c68f990b2a1dac55c4c6b94b209bc7964c3794b25a5a60fc1191e2d296652c8ba50d6a2f6611e8693007e59a4990829d0532015c8c3808b0842335c23a8ad5018e0c4419681f3228a197432a841d183e35fc24b84c0977700e43f0884f0122101c20281172d7129665dd8a5900ae11e4056817d13462f5c01c918701221f84439826727963d0a5ddca5900ae11e4056817d174a0a7414c86b5230e))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac5df8b1d008a014c7058ce7193e177496e4b1d88c6445c050815326062efc5f38c7f163a21cc427913918d92f9e16982d7022a138c28088350c6e342a5f1c5b708c62f8c5f3804717892f9e88b82d305ae0284981815318a52f8e1f28c2c8b6f15442db4b1daa7631ea2a8cbed163a0f9623183e50aa230145ecd04f179b21c4a9d455185fe0c0c07881850aa12f0e01e912a8aa302240aa846305aa0b5c2a8803d11f200b402280a1222e16de438953b189d1546627938f17890f9617f830301e2061418082f517da2f641f294ff04d230d21f2d1f702aa154204fcc3101da30ec17f830305a60b442db8ce501e2061404f8be708c605545e18bcd0eb60e5c1c8811707860f9460e8599034a201c88b8d5e979b2fec1a08550978705540788c05023a0524509409f813e04645e68bc3146249425e6c119177e308c01b809114631f848ee455185a628c204fc09f177e055423181190aa21f7c88b87f7014a0284003825501f1154604880371869027e08c815525020bfc18180f1030a0b4c1688a3106822f342a883c307ca09545f18599013d413e88b87f7232133962db8c3101da33926afc0a505221a2460c47518ea20e42672cce517da30b4538813d04d63102672cc2117da598462745b781da30c49fe8bc519ca16dc6278b1da16630b22dbcce5209e0bfc18180f1030a339401a82d505a60b446108c4f08c605542db8d5f288e1fb46208217109e0d040f8840723362c72827c041189e30d46af901584ca3102672cce5185a4e3c6104ce585a60b5c610938502a60574629c1150a02314a632c59502aa068a5eec23f2cd12f3e01a956e89a313442404bbf847a4052076c0ed18610d2e22e904e81db03b48c08c3b00f20d2c62295cf177e09bc5e78bdc86970d2c5f6807904de31745e28c4f27661a24536434b98a60d2c5edcc5d14fb09bc5f6434b89ea022c03c8a7b17da29b42ca826b0696310408b8a7c979f1a245e74a7b88a64bd2076d181187601e416980ed0542493c5c9800f14f61f9c5ed95cf19c929ee9f486c30d620c0417f82f506060b4c6228c2d17b218dc6328c4f27f6115462093bf0682177453d8c3498cb11749c495a694f7172453d40ed85a603b43f38c5281db01e417a830301da30b4632918705a62f1462780df27f627fc8fbc3411881461e23087e8a30330ec17f83030a8246040c4918697c300c49898119000e48825e7c07917c215b45e75187a3e22b54632856d1889460622f8c3b00f24604627941d10e621c43f0918717da47dc9f4800f249e2ec463251f789ca0c0417f82f5060649d45ec5187a7622f128c0c07914e2045c09d858308be0d2e5e28bed06964942895c2d505ae0ff493b50b3827629c23f3c5010fcd29c627d8a709abf051453ec75b14f9220e3fb94c28463018c23a8cd7046208ec441489182522242441d31f0159219e2f086072aa61072336d2af0a7918ee2da85fa8a931bb436340f58a92220c07a8461006a09bc8f18dfe81eb03d42a4c07909e709bc68c40f5910615b407a83a184de37da07ac4610c6200d4137881f090621cc42784070b8e16fc5f5803508c2120c439884f080e21e445c961b294221ec407887510fa1ecc43880630c020ac42ca80df2b4a1284037804b009220d41d085491bfa20746f680f509e6069c433831d2471152641a961b0c76219c4528815295608ac33683250a92137a1d0c1a903460c741d09120910709bc6fc482384a653342ec81f48fd334349c047a38f46220c43b456d80f2208c6a4856d10461fa40268f1d1e5a4a643498f2a8adb15b441187e9103e3c72411c7e90ada208c89595cf1abe42ca085d4090215357e03c803b1ab63564ab485990d2a357a859c0791a95208e8958079104642ca895c0790ada1fa4ae788e7903e352a3f4c7e900f2455c473912b1e5a35244b18f2aa257239c3f493bf08aa455c2b68f2d1e4e44ac78295c90d2e21c49e08f30a257455c796928d02722f1e1368f2091cf1fa49df8455087210d494691570ada01e441184671ab63554318858f08fe21cc438940910b257246ab8d47225620742598045081d208eae7856d8ada2f1c79c456d8fd201e48ab856d1aa63de44b18f7a8adb208c2dd87e9277e11548ab80791aa63dd47bd8035080e21542b688e72ce944ae09c817d261a1f9a411c7e9008208fcb3493bf08aa4a3408b9157242a1a5c7bf8c4b1e4a3dd47bd873110463ddc40e90b1175a052a3f4c7e9225637e28b8c32d2b8544ae3f480792256354a8aec17d016544ae89587e904de3de47bd8baf10b61f848b893eb17761d6c8ae51719e4a45c49f5512b8fd21a4ca5147e98fd201e4895904d1a3944aeae787e91bdd42c623c93568fd3119c03c8039216244ac8c09059230e56043f496a70b76045cacd518788ce59743f45181991644ae01c8467275244aa8a2c75b177544ae9e48f2aa16301e413790b121671a4c6ad50b18072119c9d4826f0d263cb282cc26f1ab5413e01c93a8a09b573c68c4ce988a65862124c2492a7d323e03c8d18991701e46a44c619172520a42fc467096a54fc3b5885f112a153a5e3d5cd178e013494c8f7b0d263de2605c50102fa043a5e3c0791aa52ede0198bb68b2313ac08e8590976f08948954b1fa69654fa4b1d13d253e2eba473c7312c75002e005825a91271154045933d09f6) (ReplayFast.packedGroup 6 0x13d43a78cdb0a76127c9c75137811611ec89b53718b1e4dc49c053b388764ee2990d32720824c846c45327a64e425c10f8dbca64f08841128d94846f119411b442787fa109a818c55b264d3fde36086bb0a0d3e7e7b183411f4d22267fb8f9f2061147e25288890a3d3f860ae81551fc13e7e2e085c51ff1296e7cf8ebc873b0e741cf8a5a9fcf3d9c1a08fe6a74f077c79f4bd988c62f628b2d14d0fc245949d353a9a69e4e2cb5a53a790e65ad29cdc7470cae1d54aa7538f822e45329c4c16923594e162bd938ca6ef04649bb53798002478a2d9c0390b653f8ea0b8fe2a6ef46ac3ef9476a4e300c4938535787660fca963d37528354a060269280a2cb4b1c3ef4b9b95b61f645abc84f2b412bfe389873b0e872e6c470473f83fe0acc8b246a38e7e1a8c3a14af985a20cac18846118c224aea578caf106ba0dd41b98afe95e32be4578837916ad2be61b2836315f145a62a0896493df27bc8b4534b86b20dc41b48b56a68b3d8cb1582691c694cfe981938b28bd4b6696c9333843e4c861138f3ea5b3368c1108d82a0fb09ac83e51c98f224722859c453216517c60c7856c846b08d42f8516d811a45b2631c58f18c5304666b8c1087a70e741e9467d85ae19f289fc46f227d327e2ce92d8988b173c6224b53866a2d4a36dc13f193d03b68ab80ec85bb1b6c16e531d82ee56da98dc00f2679341e23c8d0699eb0f2467a4445a60a1112989c46b29654c36a139344a5d3112c9994c618c7a4d2c5d74861975e178c6308860a5cf1c8422852dd8cf21592107c1550b161294275820f27e6572c4424c7f82be13c42bd8c7ea5b313d49ec52c790b259ca959c5451ebd444e2319112a55f02bc9ed8bb4a5530a7c1ec82c4a0fb09bc130907c93e7015c4f992eaa237017488d529fa2ae357a94dd59909054a6601d85c507a931160e885f518892e5e10f8b96a52b0a2c9e9528989064dec92a5287806a1ecc428929b15b54a0622e93a6a4ef49a4aed87eca4df11bc99f51518752454292fc46323c600049e9525d8e621ce47b351c1a382516a92bc4eb0ae6057c63f524b8cfe0efc3bf523f80f2070a91cc317105d4886009801b0101483e00e801501014836139827b20cd47de61582a8a3df0ec41de81c6a3bb1e2c5b851c98f121e3c5b9519b857a0cc4a744e3f9c7e17042e28e40915b22b433b519188ae339a8c0c5bb2d051a0634082130c75444e2bd848126ea48ca859c74f25d1413e01a94a6a02b444c12d500f827222627ced363006a011cb444d0982424942682c461280133be09c92f699b7114c9bb4cb782aa4d3a64ec0791f2931fe23684b5252a516a5a9c7bf0c361c22417c2d9105e08b216ec31905b92bee30d914295e72d4c57d8af106b22bca57dc36906ba2bea064c0c7019202b2634c96515522ad42658aa0951b1e245464c5dac922ae2622c6430b7103360668101251130ee27a92872392210a615d147077a02b2610c03f03ea0cacac992372b55304623a8cda97fb04840484bf388ba4eca067c499019e02f25f6c0472a712f26370819696c34f14ab64a83887610e41da83af0e551d761e4864d013e1afc35882d305a20f8c64f81430eba0e42522c06308ea1062425cb6104aa495a3a8c46323dd0f2662e83c90ea2310462e83c904d6212a3a8c84b0072027c64f811701221f8443982d305a20f8c1c8872d18fe1d445228d0919561a246824a45807202443f088730fca44ec541858d18d1212e4258bc910962fcc01d86890d26291460c4bc9813e4bcc09f9015186929166778c109097455c5f643c997fa317436186b106020bd4615860104a230ec52285db0792325c5e485c5044a293a1e4cc3b10960f2404f4bc5844e5322522c2d505a201040f843c986020bd430082510d861ac417f9157199e176c5e28227149e1a1c2e28cb707e632741e48a449097027c18082ff055230845c980a9188a212c5e28c3911a930ee61d8bec98af4e2c99c4c2b98ae2ff46158bc52bc63112667c13f25e530ae180920318432f146108c2b18f2333a610c461279621c488b92b31841382e9e5938b24d1315e62b8c5c98f3118c02394ec98af1a1462b42d781160b5416b83fd29dd2ff662e8bfd007e31e2538c13714e131ee3208453279931e69fe8c7b17d92ff604f8bfd18421ac4362808b00ae382c63c84ad122931e604580571c1610fc8d6912b0d8a0c0c97684c71232111c7ce849f201e06ac0d9853718f1403e26688f097fb31749fe900f17fa30ee1308c3a97fb2fdc1f28bfca01f0c0404e82ff054e403c1428c3aa01f23fc8954d5f80f204c264fc2d305a2327a685ca7914d60d8455b4ce782664bea3a8c2d305a21d42672ca7514d20d5c5424c9f87c60e3a63fc2d305a21d6c0a1839698f709841338c9698db098460a4be7894a4b3204fc09f17ce2fb2629c42d27e5027e130809e989f17448074c3188ba014c95b87ed0fde445c427885d10e21014616d20f0901308e01e809697cf027c5f3825d18692f9e8ab80410d861ac416a82d103f207c430f85d697c70ac40984bdd844e531a533ca6714e60d8454643e5850a50ca076c6c30d620b541688041163a175c0fc409f987603b4618809f07c92f0e0448bc287cb0f946104b1d80822f722dbc1550232561c2a8c87327e221c21f2c1c30d861ac41f28bed011215442db8be3007a)) (q (ReplayFast.packedGroup 6 0x65a287c463251101dea568aa7129a2c6445d807507e20e1c03b80930a1e42641378e4a8a1f0cb42874b1b89aa2a8a58cc3f1070e0e241044aa7865a03ac1f8936507ae06c40de8b19070e0dec1c4807b00ee2a9c7e8950f021a53bc465960a954f0fc49b29501037a22ec03a8387071208249068aa696330fc41968ad987ce03a2553ce7b04ea38ea227c44f29b128fe01e944c9177253445d4a3784c227ba4a7c43d089a14f245dd4ad07e20e1c1c48539285200fc45d89138466543a45dc3f1070e0e241bd82d129de4d940d883d7222a0f9c45d88cbac0a232a03ac2d1065a0fc41c4837b070e01d4a778913129e03a2510c03f242a02024a7c229037a06c41eb911507ce04440f688ca922701d4a7783f1071208a41c3837b25fa06f40d883d707ce04440f6960b11971bec380854318fa34444a7891290830c346754075865a01d4287c3f107c603a2105cd1f1c9e08947194209a962143a03ad4ad00ea0824a1481cf007e07d2104c3f10712082ca83838725e60cb4182884106f659ec46586870c820fe433181b10872044410449559f12048470242098412244c4a78a2129623e224a7c94f12aa03cc512879514552556540879514f1253e51c8795147d244e5148a7f01e628f2104c9131e2252c41048a250f2a28a2489cfdf1fae387446fc0392bcd2376725825d1c75232e1f8832d041652bc0744743887a113c33146d3886e1124331420b87e20e1c1968389060a210403a830d05a21a4434283f90362082ca8794292cf652b491b8081083e1c3c17586af0d5651c43bf81ed18d118b603080ac83db110c2a281ed0ad5082e196820b007e03aa105c3f1065a0c1434883f903621a141c3884100ea50a4175967b0d5e1aac371877f01d601dc31685f328e215a46344075865a082c03a80ea84170cb410586d32851082e1f882c3070e54d4105967b0e8652b411c807b2a0e232c84b82611cf1232e54c945315291d0e1f88387065a0e2418282c310821d0c2874841837a1f0c1fc474387e20e241618305065a1d0c1fc87c329611d0e1f88389037a52c2102c43d086e08121f8c32d1fb60fc4a7086d3846603aa289d5111246135448943f1a34a0fc2288c4d512490fc619692f10a261b4c2888a7f065a253c7ed830507e206f428884d514f11b4e289832d129e3f6c18283f1037a4e841f9878703621d0c28a86d306ce1c4c58c88dd11ae232c8dc82e90dda1eb442084d5163654c45914841929e0cb47ed830507e206c451e47ad874a25523a1c32d129e3f6c18283f1037a2adc51b8513a54e2a9c196894f1fb60c141f881b7037a4a9c29c8aa127420cb44a78fdb060a0fcc3c383f10362144495385130e862c845b383a501e60d9c38988e11082237c17486c916311d0e9d08513065a253c7ed830507e61e1c1f881b1037a0c3428892a70d961d0c594860916ca0d9c7a38221044e412c6d0803f05d21abc3768ad90f5a55a25b2d2a7065a57cc5b24b298f0e144c36587051192226c53b8b1986ce38323a1cb1916520e9407983670e261d0c70653a1a742253c7ed832d060a0fc40db81bd254e556eaad8a24a9cf10fca73559580ae02aa510ca2509aa2882aadd55b144155fe5158a2d0f1228a2abcc2b31429533619281ff045951ae192873e9fb73f6c4a792a7299a0fdc0de81b714424b44a35555b89aa28a2584c7950f162c5a573cae71611533619682d1299a0c241ee80e8aa733d8c12f8e50a41715e42ba9000942706f49054547944a284c2a38a2ca04b2c44587860915d13f6e19695392ab53e9e7ed8f630252048c7d34add8af62b727edcf63204a046c7ed5569822e45c49f08545012a2e92aadc117299a0ecca778511254e0cb417491a522e21abca58955b27c244242a18f80aab7045c8b894e1251a2e92a58c117296208227d2cf5b02463c3a520cfd90e063f7a51bc4d51581151621a84390ad5150e7d285451482150c51b4aaf9ece3d7c2c08f5a8a8b15142a38aaea99b0cb4a66960aa6230a9c98882a8929b0cb4a9c4947928e2532aa9c06708e657a2aa8cc9d1d19251e4a384d51295553e22a93beaa7f01e464e8de4aa7306f4074550f839e07d2a61c6e32b2a0b9a5d2cba5298637d2a83c7bf117953b621d96a29f433e847ad4fa595722aa42a68a38960f106c20b84730bb11ad658386b51c2d2c1e5838fc7024a3e92583c11f0232404a4cfd2650bf5253e19695f329d90c7e18f899f06c6253a573cae70c0e2c1aa77c6fd076a582aa76c32d01d60cb417486a929c254a40e7960b07b203a2a66c6a905d153161378f62a9872e946f681231bf552ceb198e04a96314542898aa0a65b132c48c52df875e0d325c8c061053202aa472c4c91231144619683af05d21aac1a6450f841228942878a20841328ac5538511156d08161048204874f1c4c1d38b9111ca098c9965279a4f24b8496f546d91aa4dd4a2d4b878816178c25a85ff048a2e1a936d599283d475e27591d70aea49b2a23c0312c95510e3248450a84f00ecab7541180024cfaa04c58f27e3049c629538582be4e129edc76b1ecd4b1e88b88350142138ca08525b80a64b1c92d4bcd88c60554050911717994f160ae926ea783118c4268851222e216443a934f28b6151424053b984de37d2102c2050059456e30e915a8e431c843be4c53894a314c3fe538f88a6) (q (ReplayFast.packedGroup 6 0x15fc11b52bf86724f92956c0352b614a9e8de9289a7164f2a93dc5d11bfd49667c485811f0133461308f4a873f33441cf8125025237ea464c7b514f9227627e94b68a6313fca5b45238a4614c497f489b88ce4962431c33105860532352c60928d519460ee86510da21824a9888cf1192227444d85cb0d4a218a668ccd11bdd400680185872001261e1308f4c85eb0bdc17c82f505fa0bec95f4985930e1e5c4c2525d848200fc042920f1c470cb40f8439f9c465acc1cf8e569c4733447115237811a0164ad54865a9262192910c6eb22c10af61d882bd07f11a8e3518b9f05b12d4e36f8b52a41b13d429d520ba60a1072402c0f3100946e698780b285b70c6416d482f8a2a3c4236cc6d903be20ba51bc03b0fb527be30e8420873f04a46fa431d873e07fc18e9308918b27bc51b88c51c8145be27c871b0a791dbe2d0876ea26b2adc898cab50f2e2a1a7edc58109111e163c287c49faf18c441a44158e021bfc20a4bab97522eac3cb8b748cc31af4355872924f5196632c866108a1383601a95969a271d243ab91e69a2310c43294cf9828a59ea3afc71b0ebd33d618282f704a133ce22a809499d71584a4a48e1840619ac45f4805874a23840b28805107d0ade0ff82b7045502aeafd8169003602aa66fc4e508d64e7a665c4f52a59331e4298851227621d4aa385169973118cab79401196300049c84ca380664eaa64bc501021d01de11e8077241e5aac0424c7d8ec649745d14a41a56a1fc445c863d052211bc520866e98db017420f808298d309d47a34c1d85223072630cfd127f131069a7938b11a92c5e1b8851a960b21344288fc510ea15c4b5a4b03962e2c0c582878f16012c5e6208b170f262c42620c7910f362c5261acbbb10e530a62cd938e983b011c94387ef287530666158188982b019c2fb84189803481c23f4bfba796179cab647eb808e2b6c3f59130818b03140744b9b844a2e6a5fbc8b917652f6e1308f1e97a700e409084eb27e52d9e2159474963b50fc89e452d8a5a555253ec3350e1125361da8b48877b0ef49a448af8daa0db416c432f865e530a44ac4ff0ac90fd61c383f490ef1b8c965485f8206066206ac0d52861212e12394de8ebb051497946db8026043a333c4310ae6502a217c4b5086210bc2bd86db112a153c333941f0e7f4dd420646db90ee507a361c57d10bd1ae623184611bd112a629484a885ab18047ca42d398022f0c66f42af8c6e1784230866e84f706d405640ed81da09ec3768ccb0d72331c1698c9704de2fdc020894d0c3e59a213dc25d055e19341e4827b19450abe131827b04ba32c213dc27b0c9a455c1e48261180109ee13d86c3055e0b54168873f0c3e1b6c0fc473f85aa0b440f886db8082098c60a42af81da0c0417a8251055d1b0e35c803f2cd2090c36182631a251b0e35c864d079233ca35cc6b904c21b0c076864d0e7d1b0e35c80ed0d8609bc66546c38d7209ee047827b18d91ae630082d30dda33d4076830105ea098c1368bf7192e3d1c15782512a02027c65c42d381da0b4c32683c904ba32e2169c0ed04d2097466542af8d861ac416885d703e503b637680ed19ea2f6c16982af19e90b4e1348ca2855f0abc13f8c34855f027c36d8c4081db0b5416880ed0d1a1a5c3498b1d047e33d40f881f3005e16ec169875d04de306460e8bfb080e1ccc45740ed81da1a2435c82ae81db33d40768a7c85a709bc60042af977e0b4c326868907922f4c67c8cf31096337c21582ae948300d495a87ed0fde213c3d98a41080d0abe67c830105fe291461482af2521212e31e840b0bc610944254b4780c611d41274b3188f216740ba91ca954f119c6304aa58c0a4e9a54fc791153929de023829127a529465988b470f1a1e5c3cc8ba8949f0aa40544a418c0a2b6a468c6cb299a1e2440b88d10e0925360208f9a9197193409848338f2e3d9a39fc3c919711bb632683c91891157e5298a510c06293a289c68509a31a3409844c989e2504a24ac5630782034c3c086bd098d10f601a804708c6120c9e9850f299221c40ff8323222e1cfc0508811081f0ea4060883287e3011c23187d910b621cc92a84d1081d08262af8b4880eb2ad455b8789157101cea56894d00ea0fc41c3837b07120cb49b281b107ae0f9c8b7951903de082421e8073119510f629c86ed095a0ffc27b84950a7610f480c420989560fc403a8aa7129a4d941f3832d22de079c0f785132a320f5c0d8838706f60e2410488cb0992556a465c2d10102488402d9237021a53bc46544c980e6132451a8915154a2a8453b80f30c3a00b42678a4116ce2a7a264c4c9156a544453c8a39099618740798aa916ce2902264c4c909aa2494556802d019e2d9e24c93e12211144e01080190956144a5b2d0052416400a50bd579142d288603c8a2107f11cae39591e694af1e2452b45dda55a1772594c3b105820fe2591c1532b292c8646e826104ce410258dc3b50f012b664d18ad91bf52c663919134917711e43164075a95a0fc403a94290dde22ec19682d1122603a41eb96812229244e01f891295b337bc08e8dec93df098c4f74abd807a024a170c2e12d3101d64a6807494430ecc1d8959480eb0fc41c38389041201d203bc23d144101d6553807707e20e245498a9b00ea194458d8abc80eb22ec03a8f84954f1b8c1f8832d15b2) (ReplayFast.packedGroup 6 0xf5c1aa81bb0052186c0de8447036a043c19a86fb003e391406b831103fa466448492d10052111c08782db12a624f44c780f3105d0b6e1658029088e043c18c832f0a2a24d44ae82db139d0cbe78880f311f10c661658939125e252416dc3a50632030416d86f9105102560dd8029002e10dc04a8447036a043c2b88ba5084d0b7619380bf088e0ffc21f83fd065e0c1c17f83b507660ebc16e83d713c626944b3856b0dc6131c4cc89d506c24aca0cbc6b1032d0cbe1978327066a0fcc193832f1d22176c3698397070e0d921cbc327065e176c369844925a20e5a224ce91075a0d964d988c4865f0f8c1938335017e111c21b802b002e00a42ed82c30da607d4748832f06ca06b422491e9022a2f2429a814e889326641ba934486cb0d948f4895106f24d121b2d34506f20d944a0435783ee2432193c1f7064e2432097c1f712b2266c389894513761eb4079883f100204bc2848515095626a2193c1fb124a1e5405f802b002e007c014951103f61e542138117031e111c01481b5037a043c47c892d11e20c9c1ab8908864f03041da82cb0e260d9c1d287ad100a20f42a08327118e2e3c33f892104062402213d05d037623d21d6c3af06520dec1f94357876a466218bc82d0f5902fe05f8929130a07ea16ec449088e0c241d7872a85b30ffc46140bf856e1c3c4e685db138e0adc38780bf0c36270205fc1fb0f160adc19a86f507fe0ff44e291530c02184c31389c912e20804968898d05920c5c0ef82d91386130ca899031017e24cc4ad82dd075a20a216cc1df062e08040fd878b138a1b44388848b06ae1f4c40b84cd05b208ac49983550562284a1abc5af0dea229c35388e105920b2c4c0898d133a0b041bd94e8856f07dc88089a683ef07ec0fb87690f1a27c488089cc83ef0f0c0fd907713ea07dc4f6842713ca0adc30086030bf225e215bd07713ea07ec0fb89db078627b4190842713ca1b3c72289d307fe0ff41ab867f0c5625fc4538817099610844e88629118625bc4cb81df056d0d5e83b89f503f607dc4ed83c313da0c8421389e50d9e39144e983ff07fa4cc44d084cb084610844e880690c2a18a4461897912de0d5c4cb462b8cca19fc33c897f12f2080c45f442783f60f0c0fb86cf07fa27ba0fbd07703ee273431084268c370ffc37041f7a0ee07dc31289cc83ef41dc4fa861b13d222f44e6862b132e2794015801712f607dc552461b8c2617e21abc60504020d5c36c45db8672186c2ed5077a2ca41dc0fd4427a722109a257c6ef095d27c64f887970f2227d28f3c6fd0e3203b48f349b38056005c4d981f8a2cb440448851038c3e0fea4e3c9c722030ff431284209c8b0ffc1fe8e448dc31b8425650e98aba255a2fcc40107fa17e24efcc5119f909ee00f843f04f52656312891083b7076c0ee899493b7276c4f6879b13bd12a637384a893e327c43c689eca1cf18a448850778f2e249281dc07d08453dce26589a893b71e5c3cc89da9de3132c4d545f98cf217e2722c559097d279e37e871923cd22be18a88ae9397112421f886306622ca434149858f1224924bfc98512fd25be4b7897a8bb71004015801727ca1b7c2ed49b3867207c24bcc9b313d125be4b7879712f126ce4f3879713651b3e4d389cb0f2e27320fdc1fb1f323bc4367869320ed1b3e7b98e910d9e34c4746939f188e39d2367d0771c8a07ec9cf86cf207644047ca86890ada440a81dc3fd1ee607ec9cf840120761a242fc89c90bc643a46238dd0a077439c6238dce9c8b0ff47b9842483f709bc81d8e910056005c0fd85bb0b82172474692471c8907ee7488f731a6200d420388570fba3a449cf8f731a6200d436781fb1c6140ee1318f569ee70ff47b98f7f1de240ec83bc2611ead40ee3678ef107fa01e47ca81c30c02108483b89cb22ca3a5c02993c70d1240ea8b2c45d007251942ca887310e220c442788590996101c301840c857b0cc415e5077802e007c8a5914f0105136e1ff83fd124a136c26788f128e2246282ec02b002e007c01495109de33a4470243ed8dfe0c2418686fd07d93a4621b8017012d2c1624f857100761022455d16527d51b3e21b8017012e3a4467e83fd11563a4474686cf1eae005c00f8c51047a391458295a291573a447bf86cf1eae005c00f83fd00724e9c67e8c5100f2554410b823d1156118c01c941b2b2e21c42e2885920ba537483b48ab9e063bc44558ed8a74f1b3c7ab801f249e4e3e34481c2960b0ff47348e911d1a1b3c7ab801f109a21645828deb00f2493c6988baf1d252c165828f7e9d2310dc00b80971d212c161fe8e69088e10fc9e08b051d0d3a4674886010d9e3d5c7ca8e049d231b3c7ab84370056005c00f843f228e4e3c15f80971d2207d483ac61d12213a469d38e9120e94e9e13782691c894e3e36786931ead1b3e00b86cf23264e3a367ce050d9e24161fe842312211b3e9d089110d9e189449246cf92224e849d3807b11fa038c300827304ee0ae4367890d00e624129d3c017003e53f29d0c91107fa10823f5c2270fd54e7e1fe8f72a723005c00f9504a71f12ac48a84a51f112f4e2528bd28a231444a8849bb928a266c1b389baa38703c419f910f01f2054c8e1536588f2022c27f9442a3ab0bec8ea534980ba5a42987c8712613445c97ec29128414bc604684fb14f54b2e255849c846f)))) (q (q (ReplayFast.packedGroup 6 0x5c10840d5802e0352062c01701891bce00b91368dd3005c98041f7802e07da373c01718f51b9600b90188dc7005c62646e1802e1c6a36ec01727991b4e00b91328bf3005c89744b1802e12c2228c01708a100b600b802c8baf590c8c64449889209bc369444988921b4c2fc86dd0bf21a242eb46d598c6409a2ebc6d30bf2175c64e80791e5e496c74b45f98bf21b5436946df8eb61a965dd86a48dbb48fc6bd46d984c202fa36ac2610d4d1b4e2fc8dee8d9f0a4431e889a8d93129420146a9a97a2962353cbdb1c4118ae22e95b48c534fd420145f98bf211249fd86291a9117e679185d7007a4fa42fc862b157a04e47828f271e5a13ac23192750d4b21cc46a462b8bae18a65e3803d27d23cb2313d2892671188601d8c308c3700ecacb4605a58621c22fcc5f91d2d17f62c392072ac10b2639a858d240a51620afc15f059117e62248c8b0bae00f49f481308bb71ca41a845d788923522295c28316451456252858727e5144624d94b689b735fc71344cf9d82160476344cd84da3af2257d31f237112a622e95970fb623546238b61298e16bc36b887504021ecc9de83232879125627a93b68917565c3ed86d70bcd1126af18f228437086c5fd4447a6f65072051c04708c621c443a91170f66028c0508adb24aa0a3c14680c124610b3e2b68f22859b0b3416787c6887f0d541a88af2886f125c24c92f5133d109e3759216880304c477043ffa94637e21fec78d0f222b021fad38b27890f3e9b991ba874b0d047d7435f86c20d7c5154397802e0efc10843578f4a0ab219ac01716924b9c3c0432f88ba51a218cc4e524850abe0318b9308ea0a0c157841c80570db4015431784fe31a2181c45d1f8a50da164c57527510b0e2528f3a84f71174b5a9375082108be01a850e83fb120c65887da83f700ec6f8412f9926507204acc572ac102066b68dbf1af62f646a0402b8daa22bc5cf873a805304e4a9a401f856a0f3c5cc4017a2ca007c00b8910803f0254014401787fa108400b801f084653f4a89802a805300a40fd80810f620c0a015c925265a2452014c029025e2434015891c825f020436e891d00522434040879323ce24b2015c79b124900a604087b9010203b401486e713ce24b4117802b1239025604083ff095100ae04083ff095200a648a802b002e007c0148095025e544404087190dfa10041ff80ed0d8e1b7426d412f810202543d7891922ca132c4924095925a020420080950dca196c83a85d6812b07f4117891d22ca249404a83fd123e2444304827b12020b0c470812f12410b0e13d890122ca249404a891f114e205c352427b83fa459449282c107620cd426c88f0845f07ec040878f124a265416441fd810200ac00b801f00521eec3da8510812b23f404a808105861ee448886290d3d025647e808108020ff407685fd0f722b7c4e581fb124a07f404a89e683fb24b4a73878f235e09ec48e40bf84d63d1a04ac0810dd21b9435482c301da00ac00b91771d22344c0fc88c4810324a405f8319002e007c482807d010201a4a8981fd012a1ef43df832f0c4a1c342ef86c9062e23944ba89d7132626bc100860503be08ba18bc319002e007c482807d01020254312950b122908be1b69238812b025449241fd8632005c00f8905010224841fe812f8c2a108204ac095063224140158029002e007ca88807d2a26133c48c40958632005c00f8905017e02041fe87c3084218043458615012a0d5c15c890c812b0c6447e89290d9602fc3c3890500d202541928705119e205411781fd062e04ba1b2c5c50b92428a1abc31911f90cd60de9122865f1b7c00b801f010201f431085de862f007c21f8316864f0efc88a431b85f60c2c1284319a1ce4e82181c02b002e007c0148302862f47dc155430389b6544204ac3031252025421b8017003e10fc34b8695057e33f48a38097047a440c48f81c31c7d0c0e00b801f07fa24a404a869713bd078618181e085e7050c3b742eb8b36332a16ec6fd16310b6e22b866285b3017458342d180f2353a151c1ad07e908d6151823480cf019ca7c42c98dba232215bc49719d5083e2398c14812b1cb404a41f785a230820f0c2fb2c79076e21d92e88377047410741978b3630ea07ac18f01e903ce538923c817f24a404ac0f3012a06ec199891107fa512c015842108463a443008a2113de02fc00b81f5125a0ed40a6868d1f2a1dfc35582eb032d06ee48880f3012a005c00f83fd05b6218c81d41979be2076c4bb81e112d504be0ff8201130503ce15b81fb03ee02544db8795135e16a40fb81fb136e1e544d780f313160c6c16480bf137e15642ae89ab12b2065c4cd871306c204ba0cbc0c303ee26dc37981fb017e26fc20083ff0e4a45ac998924b0cca19e44bf89790752080c17988a527be132c4d886eb135104be0fb80bf137e07ec4db8795135e15644d5855d025e599c7b9412f83ee25644db80f313160c6c36a8317128903ce0fb92d1136e03cc4d582d91ee503ce1ff8401017e07dc4df819722d64b444db81fb0f2a26bc079894507fa156424a910912b204bc0c88930832f07dc04a92d1136e07ec3ca89af01e6111c21b86ef0a7a16aa079c1f7017e26fc07989a9136e391477840f387fe14ac257409586ae0c9c2238437066a0b7430d81bb0a7a025416d819701e50b6e05f892c81e7) (q (ReplayFast.packedGroup 6 0x19ae22e84490d2619ac9c08871222e374c99c92b71ca519ae73e8de10cd6392a450c6910b551eb68ab8f848a37146c22491571f2e569c438911726723aa238ec4571d2a097c6778e9c8a3711248ab90f90f623bda05ac4491142003405a851b0e3a37f4272858f117e122238ec45d1d0a569c43888590c7f1c743fe451b8892146c31f864d0f5a240422e88cb09ca49d4ad448cba53e371a463c925026122fe9ac88728c7f231c31f48bb90e22ec46ab47bf806a2f7a31fd1570c7d080601a845d298e0804245451b8a361934224890103ae43bc2c1929f02625ad46e082b110e621c445f88748a37455c28d40b5889222843df800d016a380c22e92b101ea11e46f98ded04f205f43f38df5016222eca7848bf909e21643d9806c9143003405a8dfa8f7f1124ae7800d016a37ec31f927b1bfe380c2b684491c06569c439809f0f7e097c6f947bf9036022c22e8d1917e237cc6fa803f00ae090c627950f1fa20b7c17181f52c1e18f4143931f039641e412d8ded067e589a05ac0b5118e232c2b680791ab91eb632681d70262569c43a87b310e22164439884f0b1e0ac42b6806c839b1ce468887ac816b112494f80b52b9e356205ad29f08921654ae794650c7e21cc22b86930ba2221c0e680b519de23e228dc09d0f7e04c20e6d2f9022e10c431782db0e5a146c31e8dc0816b11746a390791aa90036224827b11ae5194439884f293e37fcae786651252247c6e9946510e6213c01d8405094223f44388859222e11740298cb7223a013c29f8203117e228405a81cd0019247e490891e92531a147204925856201b2490c6851abd247e3428d2c923b34b468b890981161b9a478c59b0d39235e46b827b0892561c43891172672380a46bc27b1ba609ec6f88e030ada09746f947d595261a442d4478b8b32160c74347418faa235c3a0446992023a3a13dc46904f611243c588f1123a5644484491d80a64cfc79e490980a64cfcae78f8d27fa355a478c4550f161124478824b0b2a573c9d48d4b02aa4bec09d8f0691e3115404486e711e204ec97d95cf1ab523c62ca93a902aa3c5a3c5c44911e21e2c79f963911f91e2e224959112121e2c48cc0791d311e2e3c584489213246474c48f1889223c4ae789091f2523c6ae7868511e124663428130922b04c475448f191e23aa2488d31b249d24361368f5e92134ff46ac48f19abe356a13dc8f104f52416a26831691932324ac348f1889223c4313864d1202207c74c48f1ab223d0a13dc46904f620167a093fb0f8519ae8de938b23b5132e22480e701be108c501427b88d2201446388f1120a09ec9fe86931ab109ee01d92a70892014c99f8d4d007a51342ca958704f621cc43c8871109e223c88b8859080a4474a2d849f099619ac4848cdb1e9d24267ab83c70f4124169fe8d4a91e34ff46ae48c9a71632da402c8c911e2201431f8ea8920315b409848f191923d0231fcd5f0c7e04c2464c8f1119123f601d958f28c90f1e1e38f5707963d1a106c03d01124d0423c805723f60aa48fe82f9041a031403e48f1918e23c49fe8d5d0ada34ca47ccd4d11eb097c6a748f188aa308c472c25d1a99238612e8ee291bb467c8fd93432a99232646388c8919f115404484f508f21142464c4551846352a463d5cf08910c3e1878309030a5812461c72d22c5226e2cc858321fd20b63ad944d028a00bcb5d481784be3ea23c0c5990b0641c2395c4550eb60514906446988921cac3c08817105a226c46187bb00a62f3479f8e0908d2558471e887108ee1404aee8fc49187205c416872b0f0209a43138e42915f561c73b887108ee445c42c8cb7269e516c709815309661404392c7250add226e39587811c7609a4416c8170e561e0473d94271c81205e40b882d107b09a479f482d905a205c3958781089220f43dd8dd6907b1cac6af84490e561e0441e8d171946375a41ec449102e1cac3c0883d04c61a3444d483d907a15b4453c2691c8520f641e889b9a3e328c719483d84ea37c2416c72b0f0211246f0882d1abe349a416cca31c75205e39587810892379c7208d5f00764eac6964781905a112440b8781107a509c0298bcd0b1e569c43988871e0e20bc4318f34907b20f43ddc5c90f75218e2528890907f357c769483d9abe3a62416c817105a20eea138f40905f04e455e482d902e1e0431588299abe3b5240bcf85102b092c79d4805994611223e9d63907f6109454a47c788ba139441d96768f8709947b147ad8e7246d23c0c4490f02569c439884f2b9e352c89c8d5a8c7f15b46e640dd8c7e20e2036c04d006a4a04ab6806d01ba101a3c0c4490f021eb4a3247bfa1f215b477b47ad90e6213cae791391b7d1cae39587ad0d263cfc22495a70076474443947bdab6a352a3ddd5a70076563a3dac45d0f5f315c9c047ad8e561eb49fe87ae8f63315ca3247af8d2639e23d6c4491aaa328c79d47a58d0a573c9fe8dbc8e57117439587a527fa1e3a3d2d3fd11b91e3eada8df08e57112422e872b2b6a1e2eae78d4a8e571e04a3288750f661cac6aa43c7878e48923c0d5cf1b111dbe0948f608ebf04a408e8d648e77097c765472ba25a3d32224c4491e451b3e02986ce8e4b1dd42d58fc48e3716341634017802e48da38cc01726c9196600b86588e27005c8b7470f802e1d7a296c0170a591c1600b92828423) (ReplayFast.packedGroup 6 0x9244904939816a102c22483550282479422a8341084631fc4978845229229d2497d3a51f1924868f28817a74a356a10dc45d102e120c4389117043602d4490892f102e0ac449c492fa9fe102c22482b1196e09e432681311d3924a60988d329243086c205808f04f6180422e8817090621c488b84490562248465b892e902f256440b9157125225648ab8be29253075c4944959902e086c034840b011e09ec3008425044e0ac40348601259d205e40b895922ae3c5a40bc9590436023c22e840b04f6256c01e821b0816023c13d80b508ba513440b929b1f51205e138881692b3257410d80b512b253fc158896712d7097c74e4967a2ae04c24acc08f08ba102c13d932f12b12576205821b1192112210dc2630435256e94d8d6092b34a6c6a5421b816a05048f2821b03ae010497c919d1252356a10dc2b1043604c4667895384ba193e12f8f34843702d48f2845d0436193c3d993d4843702d48f2825d0436352a4a8c25d1e811b3e2f186ce92930b4469e491f8b1e1122327ce99225a34ca0afd53d1e7902d605a864f011e102c0af806d089211747888c4709063554438929f222e32dc75140b58c9e023c205815f00da112422e938110e630e4427891f016a24c4285c5c10a16100a498c931253e4ff47544931a2ae356a05ac45d270221c442c91170b1e0104300840b013a014c99f8bd929ba02d47898d4708ee4a349df81170876016248fc40b02be193c224845d2702247c43988870b1e24c494f8be71d2924c6047840b02be01b4224845d270230e44398887280e351a48fc45d270221c488b8bd9223a0a14784464f8c9e023c205815f00da180422e891e8c9f023c205815f00da112422e938110e630e442795a31e0e352c5ec803d1d324fa46af415f92620104a5d864f02be25161368f5c928353943ed49318c9e20540af464f82be24c4020864f297624f61368f0a9273098c784464f82be13ac22e88d510e6221c427864f20f124c622e954908ba24c4ada8f06926b24646a5493189d624c46a58933807a09b4a5d8f349263117489c9351109924be32681311d3609d474c492d84963cca2fed21518a1057e0af87ad0bf9057e2fe845d2a924efc21c8435251a045c8ab804129763d8c6ad8f17253e13ac75482c902be3e647c6859f060524a610d8ea88bfb17f47c285fd199e3cec1328f5c91fb013422e8f3b11fa3d322fed5d50bf924969998fbc8c43109452345fd881618843de84ab124a00f49fe807929765adc7b185fd1f62509c75a45fd89d6048c2fe8ea8924b108c3f7c4a515211ef67c293fd1aa918863108d4d007a2492310c7bd0fde24a4976892d0c423a8a496d2ed08ba24b4ada8e98925b4ff441d492992523e147c08457199e15ec27895fd25f63d74b5a8007022e0d0499249298c5618fc79e4925a7d23d4a490cf0725363c5248fcf3b10bb4a6c7c147bd8f7a35523f7c25d1e0d18863108f3a8437311c01a9695256e528420387ef222e1b5c3d9885d10e2086c56d48fda25a1f643eb87b3109e216443a8c2d294123e6aea87bd88ba1ef2335c66b2baa35346a5803b256e47443f648d7ab3a419a0e6c58f1e823cd42e081cc8a171eac28548bf88ba023c205806d08924e0461c8d5a8a1718dc28592748d93170436448639b2a09746c4463fa83a21c442c845d0c7d1f1e21c84350ef605dc2b7464f8b0e1294327420188ee08023dac4ff08a11ebe1368da48ba709b4857451b87ee0f1c54240b59d5632dc78c409588f24572036c449016a003404a806d1bfe163c255868b0b5633dc550441180f2374a1e1c00d08920254036904c816b003404a8dfb00db117422480410f5e163c20880b500da4a343468117277e10d421d938100b308f4438887b222e203c88e8283058a0f0c0d480d924a6007402c805b242a07c48bc94ef0d0501b605a82b10f5e112433281d70d1a11749c0887310e221d442788590f66163c0368d58816b1ebc22480b50822146c2e6c2631ea1146e04f851b2ac221c488b934f02a621cc44386370f8e163c1318053179a17344318f468b9b090c2e68f09027230fc7a793e1192e0d2405d85d31fa1146e2c7866503ae569c439887110ea213c42c87b304c601b46a644118f5e112428d841100f21a3475344118562163c33281d708ba1a34212938110e621c443a884f10b21ecc208806d1a7d104623d93bf249e47c4150843b008a2974549841104aa178453a86830d1e43a228dc7af089211749c08873016a193431b826d20f204c428d47af816a3e0c34687a584c63d32324c035299102d605a91571f25134643891170a2502d622480b509a21a1422e938110e2445c3468513a56e3d4a268c4d121e6115c029933f21d61ba43438fd921ee05542cc93a8840313fc3248450816b02d475386851d5102d622480b50a264a7c224845d270219940eb8d5910e22164100956c816b02d477b86851de913463428f84816b1e9426890f2812b112405a80950f5e374c45f87b51c0522fe3138e7c8f5f11243d788bf0b1e235c62b94a891af1ebc45f8053179a232c78c882f04da3d92465d5cf1ab922fe3d786271f0d1ebe22e8ea30b1e3aac95894a910e6221c335858f1d2a20bc4318e9c8cd75754699451b9d2a3a7409c928c812b02d4006845d0892146c04a8e791d161ebc6f240958cd63a3c73d80951bcd))) (q (ReplayFast.packedGroup 6 0x3a142f18421152d1986006845d1a5e34a42f189bd279612cc39f44bf8bae180420584490cc201e434f854108a6102c25f4661801a116c69745d788161124006845d0cc21c7497680791d0a39342f185d68e3b003422e8d2f1a52178c9e593c710f2011445c908b050656b2330c00d0c7e116c73e424b807e208a06dc24b01b61982274c4e901b9112e9768dd28697235c70142cd8b265432125d59d0495087623b856f08961a0a0afcd2f00f237a2070c843092a054c25991c1269d036e12589351196057c46c812117e600c4026845d0492161ca00928110e2038406d9117059a48a45b09433269e087437b915082bf24d4018824b17ba102c30080690852099c0af824906961a248209043121e1b9a1a5c40b126a092c13393c902be0d2c224824920d241bc6218c9a82bf232c205824b126a099c484834b049211240af871d04de419a38ec477119613d438e4909849624d49e4948e9197092c49a803117ba4f24133840b11962fcc2248f432d2e092448489931e6524263449042919724d4018824b17ba236407681172792099c4c6898f11961a2476489092081232e465898f081624d4125826700622f7446c80ed2792045c4c6834b08924dbc1378ed4931f24d4125826700622f7446c80ed2792045c4c6824920861a24137906c931b102c83490471dae32d41a58249089241bc2ce817508f24e545c883d907d22ed249ac98d2d2e1a2449a472590b2516c2599117269e054c23b8724926b092c4c78267126a26324c9d36f1d31263e92d948e931b09841338f32930b05a49fb44bf8af612d425f427d8b4233a2125c985049609f24c0c68d1d2509f64c086608497260413e824b0d2625724c5c00d1bf926164c08804930700346e9498184fa0ac41378267130200e4254498184ce3cfc13e8c9d04de1a4c6c6497f80264bfa4bdced300f2362a4bbc36d14d109f64bb88bf12ee3ccc4658977001a09f4b148b2092f31ff476f427d8d4a1d6c13e8f4692ef098412e866092eb444c694497190e6213c680495d801a38024a2c7fd1cf924f60068e048aab04c46f3448b8ffa2c82144c45d11aa21c488b8859223a14fc144848a8a572ecc2958554925b12d42bd869f097f16843a78aa92a6e12fc27b853491fb003470148d7885e550a465c00d118922fe0068df2900b00346ff47bb89ea11dc38ec59d060519860068df080b33464006c05908aa026402c813b0019144e8c9801308aa4fec27d927e839b19841a640b584c63d3a02cc0b500b21eb40e643c38b4e2a4a05ac08f0816073405a809700da016422e889f1aaa20bc4a2409782664a3202cc1cd0082023c22e840b078601a4289928d27fa025c08b8435087602d44028133089201b42c793810c0221c442c893129ba01647cb4513900a0f0c0e6808f08ba102c05a80f1253e22fc224806d270221c488b88590a263aa438e8e9a8a2759dca6e851308ae4adc3dd8f4e917f02d41e181cd100a464494f84d11d512016047840b117e201403648c990e6213c36448bf878602d40998abc87870734047845d0816232446b84490786163c24080b510e2445c42c88bf1872115c498967729ba355c37488ca91af07349468133016923260e6808f0816232440283c291934a34099800c902b13942ba9205283918ae1368e9c84f747a408841cd8c56567413d81cd001a023c205806d19123a8a315cf3b04f718ac40a81cd001a023c22e840b04f6112403693811d3201e446b4815839a2054ace88c911fa4ff441448fd8c9a23e60988e989193003422e840b11923224224938111af30e46a548c9988e34e240ac45d2b6a0034047840b00da32240e68e988f771ba47aa427b99123a620e6c00d011e102c13d844900da07343dd88d708ae23e4464881491f3023c205827b00da073422487bb11ae115c029800d0dd24cfc7c047bb88ba4e04439884f00a64f1cad18053267e00347a084570f7523267c38bb70f792056029933f278e419437490688f773d0c7a086e91e790736047840b04f601b422488c9102a00343dd88d510e61eac443864d1a9620bc0e648c9811e102c13d8c4700d909ee006813325e609ec464959d1e81232640a880591aa21cc427845d0a1509ee13d800d02664bcc7c2827b001a04cc979845d0cd756d47a0427b902a18ac13d86271e8509ee125827b0d1a3cfa13dc66b125a09ea335c26304f709ec47e806911f109ee13d845709a31174268848284f702740068ce70cd6355210dc26d1f91003605a93fb001a09ec49e400d900a09ec006821b009a4f1c78c400d88162324224800d0169086e13d8f170d12086a464c27b016a4e9478b421b84f6086c784480591924ff440248c99a8e09ee05a88c912ba25c4aa7818f011e1174205889f04f525c605a845511924efc22a8c2312df09a46a5495d881611248fc80b492b704c474d48c99192201605a8455277e2012490cd8f04ca0b42464c95d27fa256c490818f016a1154464868912de4efc2b68f4327f609947b2496f9a664f24755495d84363d4c8ab8921043602d44ad808912b9259e7648e151dcd2576799803b1c2a17147aa8bdf0dce3d3a4adc0b512420036205818f011e553c00648c9919224824acc035173524862058449124202d449cd3fb274a3d8a497c1311dc924862058449016a24e4490892f23be4e947544921816a) (q (ReplayFast.packedGroup 6 0x8740b2886d11a908760c795cf051d0596037800d08ba037670195b31be5030e439887110ea213c42c87b3118d01be03780c30d1a2012037c06f01b90386006904c8187030c029804d001a038499f8dfc81c301bc006895d01c209b49dc40e1809a01bc30080c300da038427a847712ba0c0c3508053065e1784620815327a60a0ca3684b3043a1da42b881550c02102c21088d510f2223c036804d01b6003422e8165047a08b20b2c1530c0238146f68703027a59343d0914303262b9a061c9830186059403780790496117400680790459092e026800d08ba3a0c6968c3928bd05960618079001a11740b2822d913e34620b2c06d009a0034ae7891c818701bc00680c31bce098c6ec40c3826201be036804d031e01bc00680db018649ec34486412d061a1c1e383f712161b9c0298685267e3a02061c04d00de014c99f800d1bfa1804036840b0dce1084487406f88ba120c43987f9001a036c026806d00de1904229818f013e37f44c186f309f213dc27d80c301fa2fc46fa94b72d05030e0068dec80df114c27a86f31ba501b6061806f00a6102c026818f00da00349e38e02818701bc029804d031e003499f88af009a01bc029800d267e37f40b2804d031e01bc22e938110e22164a2d84b300a62f6400680c308ee1a3c39285ab0a024b1c31b8e18818701bc026800d01861a2472586871cfe18148dd406f801a374c0068dfb045a0134205818f00da11749c0887110b252643008069085221d43d9858f0496169468780df00de280c30385ee845b01340c7800d045a0a34147c56d02bd0a360068df3081601340c7806d009a11749c0887911720034ad98e02849710a4549422d801a323c0b2c0c301bb22fc00693548187102c026818f00da00342c78601031e10842558cf716fa1a1c2d5405589de0372026c8d5009a0a3c1468626809b2354146800d1bfa37ec438822d08ee092c026845d081a0a3c42c945b096618dc96385710a7e178488b911d05064d3c0a9821d0ed2015434780c30752080c43c888f10e61eac1468665001a41e40b2880311463814398879d27be194a147c00d081611241168055051a37f49b78dd28497103402a80db045a102c224800d04960a34147823d0822014c3dd84de851f0034205844904960a34694859d001a102c224822d00aa092c1468d29089611dc27a8302851b444c11680552bfa011492789828497103406d805508161124006848700a60a3411e824b27a60a0cb20826d1cad092e06d840b08920154116840d090e014c146823d04960a3c26f864d056255842c3887910e2223c88b8859223a4d3ca2d853f0506054c06184b30df21784b20821d0ec61da48f485550e622954540879d0f3e0b2c381831c8aab10341368f6689bf4f4c13682832c823d7a147c0550d1e08b2146c48704961034116805508161124006845d17822ef469385fd0c6e11dc2c3956110e621e4438883920f2223c88b88590d1e138c68d911d269e516c698816d051a0a3c25980c30e6215bc0b2876910061e743cf83210fe9121e1258055045a102c224800d0822112e68b936f1a51092e20680db045a102c224800d08ba444c12584e52c0d103602a822d001a1a247004055801a103402a8487045a102c224845d2226393423b84f50b3a03847e2967f1ead10361f2805580aa1934006863e80ab1174aff800d079208b4205844901b6016402a844b0b950156006822d0aaa1a1406d840b045a15ec25a8059007e19940eb845d08425ad4afe887310e221d4022800100aa213c42c887d080e101420686d70bce180c26f80d900fd189e116840b08920034438911710b24d3ca2d8153096648bc6fe45cb9bc63034b094487801a121c3228626890f172c006822d08ba19147258e7b0d0e39fc30284868c8b172cab08871222e172c00692b71be5172e00685cb0c9a18fe0988dd28b97003411685550d0a0f2420584210c7e00342e5463f801a08b4205844901b6117412587fd0c7e00bc322844b1a3119166f18d29181a27ca313c2631c9517f600689748bcb379c6968c172c25092e6048c050495172e6238dfe84973784b098d26845b0034701822d0496003403c93cb2bc23462116c22d001a04c42e5422d845a23f2125c627130508b6116824b0d2600342e5c98300a64a546f943f18b2639fa125c22d001a092c9e48de526fa00d4af0943d07e2516426b93608497036c006840b049649ec695803f0b9608f42fe45cb801a092c6f292a71c9d092e06d800d0816178c210824b24b6345a125c03f10462a5a122c01328c108b60068e0308161124122822d04961a4c006845d11aa21cc43c8871117221649f784b3131611e40ba834b1be512fe32287b4869718f414393590ce2138c3b4856e864b190caef424b849208b2122c22d001a37fc9e488fc845b1934205844901b60034125927b097e4bb402b834b04864a2c06c82451bfa0034701941f01b6075c22e887110ea216443e84b52bfa15ec26e84df14962aac20680550dae0c942f285cb102608b22ebc63d25a50d2e25f807925da0d2c229800d081624b474044bf869600346958d2f0d26347c25f8d291886097c69044bf801a34ac3498d1f050e15ec21784890d2221e45fb8d30869700341a5941900b10d2e006834b001a37ea125c40b0892036c00686010bae12fc33092ed0496) (ReplayFast.packedGroup 6 0x55408c85510d0e1e04a2c485988c63ea47d7812502ba1544a2f48318f561cfc32292f1220a17bc78288310d120984803483188a6190441887198eb61c62418c6611fea3fb408f948527d51eae39f8645220a17bc3d586e7106237fc2318689004a4a6ca9788f7050a24da418c4631c3e4a6c71547ab8e7e191497891050bde061c41888591d023f843d548598bde1cfc882864525e2061c41885fd1c7a05743d5c5830f5628e2418ce1f1c5638a401d929d10a221d47ed86871c61204e01d8802900b075420e4803ab5e4a723fad41117bd1ed62cc858321991cfe342873e8f630f1c50e473f84b21a2439f905304ba41fa39fc6890bde0964224873f0f6240f47668fab0b2a12240aa8285284621c23d8c2591eda17bc3d8473f8e7e1a2412c87b50fea38dc130903c8feb09643da87bb84ce097472347b5807a00a23d8d57d08911eae34385a88e7f096434487258e4a40f412f90488e4b099412e8f468bdf4ff42f7471d84ba3d2a2f7c5ef0d121c7479c82731e951c7671c86f984ba392231fc03b0c1b1714ac78fda8bdf17bc31f949c8bdf18fc2f791051bca375c2e295a310aa1f3c34486871bb237ac110860c8c7f17bc3228453220a190431f875b0df21c6601c84632b16565a37cc68918864bc438c8e4f1c2e3a04a0f8871222e1be238cc6891886118c241887310e2213c88b95a31c66382471e86f9850a4bba31fc5ef0d12441431f91270cc21b7e79982771e6918fe231863f0dbe3cfc1388e4e8dbf118c2418873109e568c6f846d9a53637fa322c6450db21a2474d82731d311b6632286892ae22c82352c4d91541198623180390ca71714acb46458bde44146e98df1007617f4ab78e788c7f396494d8e348c4f1a3c6f545ef8d0a17ba302c267207a09dc82445ef84b21a2431385ef04b21a24302803904b21904133903d1d9a118cacb82770b765a0c8244627a0fe414c1398e5c8c0b37747318e370bfb118c94d45ef84b23da46fb82671d9a55c482a40c3818621ca2f1c14f174a23ca2e5c965123515a622f84631ddd14668f782a689a313ac25285870a2a134428c455589d630021d1c6d1074514fe3818ad08a1b1b848bf44ef88a613ec3794087a22a021a26fc14711e513464428003110512a60ae91a28937471407e448798963124363446982ee2332225c5771ce90c765fe93af1e09096612c8689001a3d2a12cc25904c20c7212cd157001a0962214c2b119a1104615c8b7723ba2de2206cff708a1102e12e8eb887cb4b647a343a9805a0d2e24d80bc868737cc197c25d1be10c760068df8851f4d1c70c420ba666082a144c6f30e32227212cc25d1e71095e12f8dda81b715b46ae40c38ff21f8409084eb20f22ff412c800301fd013610b9640801b578c12b804d11aa315c006803901b6075c22e88d50fb6473443886d7222e216488e853f040609bc2f3404d801a095c04e80c30386013422e960d07ca366a061c00d04ae027402680c31f2a496c3448d5c8187095c06182890c9a003401c80db03ae117446a87db239a21c436b911710b2447429f82032672179a144c04d07ca496c6ce40c38c9a095c02686650512030c3428d988513095c0268289081618041f28425121e1b9ca3684b51b2d095e12b800d04de01346ad42578512013400686df04ae0a3c3498c26851f1a2400686df009a340c9e385e3008a003402686df0d12340c352874f11aa21e445c826b1a7a3d9c2b6939929063d7a144c28f0562003413782890072036c0eb84a885130a240268d5485bb0b742b44303842246e2147d5e304af0134006806f84c23532036c23d2c810136026826f00190136006804d247e01340378f52809b0134036825700f2003436f8c9d24b65632036c06d04af01341478079001a327492d82571d450a3e0068987051358a4006425788ba4f1c00087fc809b013400680790386036c11e803f08161a4c628801d01b608f401f9559001908b602b91f7228d08760938f8681c3293406ec2b9150d013602680dd09a2003436f83e5017d0376026806d00de24ba036c00d0dbe1b62026c06d0099030e006803901b6075c144406d87ca3d3400688ab0072117446a94330fb621c4286825710690136205804d089201b40378f5480db0f24036406f84c20032036c06d001a117401c826112f101b600680db2c2611ec9c488d510e61f8403693ed04c232f2036c26118e10166a728830809b00341a18986801b08b400687b1009900360068dd300b201b4326806f009a063c06d81d7001a117448081311d0a0a3c2c1945f113e030a036c06f001a013402c821d00de0034026818f08d2037407083030d2201b2181c00d1be60a3612f8df480db24f4026818f0b5200343c580db045a1744036845300de1d6c627968304524b44390853b070e2eac3b58dfc81bb235443c88b900de003422e80dd1bfd092e229958480b300346e980590c9a01bc026800d043a04c20b2c8f1152501660068dd302ca01bc026800d043a1174241887b101e21e445c88731036036c300804d2b9e022c03684f500de00340c7846908a611e4228862f24f6027c02c803f048608b42ca8bf11be60a1c9ac825f1bea1d6c627869103ea244c7e882e305be24f40e5931f079a096c1a5833f22c2045429e8ded022e03dc0d2422d80de23f20b2c805001a374c037804d001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x892110c2251eda22c45ab8872843f1d5c3634201859200dc6aa803703b21a14164868704024fa40178d590b8a565c1ea84630b1a3512100c03703b203c410f864d07920b24344868508ae1904044847708a213f4100868719ae333c5a384470bc217d42db86c70eae08a42dd848910f21f3c6ac82210c15111e2c78c7285931a1434384471f060b240198b9b0b8a14841ea42c983b2115c078821f088e1a2401b93271f061904044847708a213f4100864d0792335c5a385e10bea1b1c3ab82290b76182c5ab88a8843f00dc344821f0d0a09741644225999e112210fc1d901e21a1c342821f199e089422f885c844b43c487590230b324a6210fc1d901e2333c342868718c61a24019825d07aa17147a840f181e2087c12c80371aa1087e34281d904b200dc078821f08ae18fc374808904021a2401986b506a2097411246b59dd242a45e28f468c43011c99f421f83b2115c37986b50dd2176c12c80f10d1200dc10f8d9f1ace0d0434286d91b2108967da83410449087e36f821f01e21a2401b8685049a188236fc25903b203c434486b51eb200cc22b86f30dd2138c8408fb50246145236cc24d1b5608845214225849a42141128a428d6b096407880370c7e31d494d86851b5518fe12c80f10d1200dc3428033049a18fc10f86208c7f42048428803210503c601b86890c7e03c4431825d284e34ea31fc03703b218fc044845725ea1a1421594750ac22b522dbd48d006e36642db8d728c7f1a140b180f10d1200dc31f803704e20b261648d948c7f34f42fe8da2894704a46a443e588562a4a164cd991026365a078c1d908ae022434480f102c64bd427180370d0e1a1412682c909450dae3cc835b1ecd0b269999321044a24941f28f5702460b2477141dd8f123f9a0b1c0370d0a2e4c0b0c67b168d03c6342868703b2022422b92f50d1200dc0ee850101e200cc0b0932729923bd477d863f1de50586019836b0b8a058c0b0436b87aa565c2ba858d08c63c020eec0370d121a1434381d90112115c97a85050a0200cc3208c890d6a1b642d383f7049a00cc331917f03ba4c9c7c185c5165e2d041b7901083bb318c1ea85c503ba0daa35ac1d919121a1c044845725ea140401986b50db316ec1ea959711b6318c22f90228d6b0764044845725ea14043438c890b4e1a241fb80370d0a0934282803304521cb48bf86b5264e1b642e28b2f164e2d041b490108db342b413890968d6b318c40a83d50b8a3e2a330c30b0982554a0b1cea702c63e2a1b5c76f18c6404c592836b1659077e5358a4d03be2ac20b0ccc9198a3b8c0b0909c8417163caeb41d98416076479c45ef8f4e4bd2251c42b148d082e0ec82670d121be20ecc25903b23cdc0ec8df10d0a076401b8d4b094607643448f3f25e2082c34385ef0eb61c645dd86b51db221cc3308fdb18863b4a2f7c26b0bdd082e018864101161b9c34386df0eb65a0c5dd85bb10e6565c22f91a720e10766105826703b1082e342820b08be099c36c420b84ce128c01b8689049a082c47d86e704ba39323ddc6e70f5710ac487454f8312034c5b344a3806e128c6a584a31e76128c2a78df08bdf3b2ca7d8f468a9f00c4af345218b263bea277c5590b4d13662b1841c8947099c6fd81d9088f00ccaf342738966153a111c5a71499086609191aa83b300dc68c4163888e2e5a0b0c033008e15d4a0e938d10e621d40b08163109e1ecca50840715b6128c111821903b21f2201bd3fd09de136401b82731e71136601b84d900f23d2a277cdf9006f4ff426c852109de00dc26c85ef1be11cfe51894768bdf01e446f8b208a43096401b8f3689df441402b847b011646b42909146806f4ff42f78273006d0d0e60c80ac806f17bc26c84ef0686441402b847b011646b48a385210e7e00dc03c8f4c806f00dc27581210a291cfe03c8f088a4329ec15b85208bdf136412e855180f237ca290d42d27c61072277c4d900f209643dd434389b201e4277852106862c842c7803b27e1148626c898500f21a9c139825d1c4113669fe87ab0e7e20c497884530aa244142f78859022e3e84344875b0a4213643739369004a253caa2892304e639bc3818e7489b34bc4344818709b114867d681191c71136697884d9023209cc7db44d9a5e244147378ddf1c2239b472485c502aa088451d88f7145e29ec3118a3d0afe28e4519852100f628d426c89f890b31eac418855110b23ce43738df90d1209cc01248598f561cfc41892f10aa221647d68e391d9e4ddc83048598aa221646ef868904e63b7242cc73f10624bc43d58551220a21642e287cd1bf121667378fd326ee4372418d3fd0aa220c482f82671cd520c63d585510e7e441441893231cdd20c63d58551106221649008e389063154441848598b8a1f342a88df89063049c6fc47ab8aa217bc792464584e23d7a2dbc58f253115469fe873f220a17bc32292f10aa216dc33086891d4e1ad635a8b631d5d1ad608c94770f9a1a1c3f085c510e646ec76c46619d7209cc3448eba8b6f374c2a8c73f0c8a4bc488285ef0c82118c3d585510b6e1ad464845b78dce118c38c8661106216dc1778fa88e33114c3208718906319848c445518f56118c39f864525e217bc320883110b2154435ac0392302565a2a8d10525e23f8423186b50aa2506a42cc4530c821c64231866110b2) (ReplayFast.packedGroup 6 0x1f0408741098bc601c401b86870d1219040f9914f021a045c0a8814f09560914396865f25ea17e408485a312ca218c53c835d14d5091601b803f03f2009c0f9824100ba190433186f1048a209c0db83f31506474c96f83c100fd0916076847300ba1be4622861923d2589a086c037007e07e401381f30482178c239864104ee197c3708209252609148cd83f306fe1a0c1d9810d174a287c2098a22848b09141af86e906d10d7e2d1896518b909de01b803f03f2009c48981f30c82198c1148037048209dc1fb917707e62a0c96f8767174a55fc1af43718f1228b213bc24503ba19fc30c91e9021a1b545d28f4706ee28720eec3fd03b9082602e84730cf212c420e40e1807e0904196807c80e31a1c07086890bc611cc32f86e122fe4bd4396807122aa19041048117029e04242fc86d510c50826344807119ea178c070865f25ea1a1c01b84730dc245fc9ee8209229e4554122827706d32e9450e8a290f2228b213bc6870d1201c48aa80e10bc611cc32f86e122fe091467a92f5006e4f7410487610d5e453c32085f904ee0da40df91592212554a1b4c39f0b4e2c0a13bd2850daa3d6c2d186b4848b3d9ca598a1d06d22862070c6890d0e01c48a79155106203840a781510d121a1c038914f19ea455418d85e3006e1bb432082230452091408a8013004e07e43148af8848b045c0d7810102da0914223832b03c607a4982802c848b3d9c557913110c50386344868700e2453c8aa86ed0c9a07741fe91e901c22e943d883d281c30384114811083bb3d9ca5981b1943a0dc451540e199ea00dc32082230452044c009802703f20cac44140718d12178c3438473006e228c13b914b0a1a038403881b11426486418383b5075e01cc0ee82450219038601b868704ee452c2398689114603840a781ab04523f444188114836729e4543835b156d038613b803708e61a2434388a3045207cc7e88877117e2e940878113036605b48f486df2966038213bc03704ee4e7413b803708e61a2434388a3113a053c0d6822903e63f441d68114913b09dc01b84730d121a1c45188ab038222740f988c790ee0ca41d683f3076a077244ec89d0a02168a455c0370d121a1c1d983f3065207ca454cf67155e01d20eecba503b909de01b84730d121a1c454814f011a143413b822903e63f4408a8877106347a4413c3fd0f0109de01b84730d0e053c046850d0d12228c0d7810302da07cc43b80e1104e1e041fe867910623d4413b8dfe81c33d1c55780e0915300dc2398687115214342f1c08d0bc522a6344803708e61a1c45181c9037e22a443b82291fa222fc5d2811321d222aa45fca1d142a289c5158a29115f1e5c32848ab87fa52cc7b348a983e600da451c3f7073e054450e8a15144e23cc1e388a30a1a28ac1b68a1910ee28a43cb86092069143632f850d03e5228e7a38d75044e404a44ec10f02220eb4122488388560aee10782ba90c73d6c7a38f5f102a098472b485d8022008c0fa4859829e1a1c344803704523f4408a91e903da259438c878086ef0ad4576879715dd0d9e42c837716aa0d9c5ad485996162bf41b08af49093455442387809063157c30486071575209e53f8ac106b62a2a1feca8f07fa2a34545481383824d5c0e4480388e61be407681bf0ade0eb427f86c68a9b2b0c51e854d15591f3e52a8a5714a5077650a8a27143628a45158a2d0c1207721e9ca1b145228ac1e98a1c8f932cac5968b4307a62d120b0c161228d186602e86188f1b06640bb817109fe0c4436384b72aa51c765748b1316222c5481288d115d518662398679228210722b7c473096e13f420e86790add0f068f78687006e31142398641078245dc0d6868303da18642a189651a163d7a1e0c1c710be0f0438e47819eae097c7b3402b932200ac4ee44ff89fe57423b7c96500e9082623986790412107226cc4730cf2136238ec44707d914865158b0914490d7e7b3852106bd1c665d591c9174e1e345b846f98e0221221f6c6df1ecd088e2398cd707d903762d380dd044502be0768473172602bc33d8bb88dbf592454746d9950e0ad453046d58daa0d74a2e46d594ca0da453942d785ae584a35acf5f1ece160462e463f862218a6215820e86bf28641af8a1a8a4318a42908e7e8c5304ac08f8fde889739ac2258e6c8c171e9c08745b79fca37246848e868a43048c70e4447a696299a1d2c7cd1d0e39fc9568d3085930e9416487cd1ced0e962c085750f9a39fa164c58d1f210aee652824da60a17aa0ecc8db0da903c62528628806f00dc79c80370d121c7201bc68504b200dc1648f36806f1a140ec80f10c82022437382c9006e1a1ca269683005e16ec667824d08be565a126cff50f020f5201bc2c9006e352c16481d90112115c97a864101e245b42ed80370d1209343738f3326660e9422f80890d12115c97a8f3309c6120c4398879104e1a1c41c91f904be3d9c7f683cd05750e967af83a5148503f6a2f943501f90b2601b82c90d122392164c1d901e21d7422381d9011203c437382c8888f09743448f50859300cc2e2959708be09947af416384ca3d1a078c25901e23cdc34280f1006e058c6a542258eae198a110c789074d0806394834c82c7058c07886891e7e00d47998bc51d3103c601b82590402354410081d901e21a1434382590442431485f92990b32)) (q (ReplayFast.packedGroup 6 0x93c33d867917261514669818483bb005c32e86ed00ca461421c865f08d207a41f081dc83d311cc98281e90ace13642b241e9897a18fa0eec18f006e0d54326831319e20b7c33b93dd09b210ac54e8a9b152a0e8c5424161917a453c0f941518f8e10ac12640658d0e168c03240dd806a00e468c4065806e455c3448065006e005c06e868708e6190437681510cc61d241c48b1b040e07ca0a8c65b002e1a2437680dd044a0194343847302a2018c0b091d50685058666b847307c24aba0a8c03701ba1a1c03285d514fa1a241128151030e05840ee92f5129a06c456c81e8840f0cc410341e98a42151c0ec90e283632b6451241618d1200dc00b80dd0d0e01942ea8a7d06aa19941be85cb25ea25344b2807595722ad453c8ab700ea1b2c1d38f5682a31a2401b801701ba1a1c03285d514fa16ec112847307ae05440ee8335036214840b0807483bb246c0b088f282a3019400b83e107ae1a2401b80dd0d0e175453e85bb0dda11cc320811702a207a419a8075040e077416487cf1ef2089c6a941e98f52249a032c6870b4603743448225006e005c32081e906d2198c076874900ca0dde32080370cc61a1c9228011004602240fc818d071a23ca1b4c03722ae0374344822503d21a1c2dd81b0844b00dc00b8c450c82023497a82230a06141437687a7296e08920f4c689006e005c06e86870c820da433180ed0eae1d240f4837725ea019628386b7092e10ac032437fa43a592462e879b158501962f5800f27ba019490a82df19ea11121bbc01100462b840fa8cf527a10da632d842b15362a4c3cc8a848637004401192bf11c5081618d82051eed0c6e2cc8c630b02408a102c5771ee9037632f80dc83df10e47e88527093907a645e91d903e505864da818d0b1a496206ec037002e11cc32080ed0d0e1a2432e816105be037411181e90cf20ed458d836924161af418d84c083d319043448037002e058406e837b070e1a1c45e82df0cba03b422b843908e6081c7e881130b460d54332876f1eae06345158a2d144e286c36883a681bb1a1c0b08017006e0b7c32e868901da115c23980dd0dfa19fc33c8957072a0da40f48cf504a2482c10280cf026a07bc277837683df04240ee81ef0b32098426d437794c2095612a8a7886d311cc90a824e81bb1a1c2d180dc85d3559cab140dd806e005c320847301da1a240b082df040e1a1c45e83711eae037401b80170d121a1c0b088bd0c8211cc07682df040e115c174836886eb2dbc15c8b4086e72c3c5748b011622194458943718e3229440ee8411057247243ca8b7a86d34e5c0e442e9822e1b7c0a88f7f05d221cc3f0827b1902494473f83618aea3a1a13dca4d150e2adc3288ab482c31974344803703e60584198862904a1058601b865d002e07cc343839907220cfc4ab816104f6169a0b0c64108e603b434480370cba005c0f986870722255c10382f90732453c67a93dd08ae05840a486df19a63d5c98881090db1081e67a831b04a24444103868284f7005c09a81170d0e453c10b84570ae20ff47bf848910e61f843fc80910002000c13d8f8882c3005c01b8399026a19740f993dd08e6058445642e98906117c7c8427b8b6e4a9422f8d7121aa3872048c7e1012238120f7ccd1089507760ee85770b1a423a0eed0950b02423206ecf7f03b203720d8c151031b255478d414f96ca160c8ba4017806e455c00b410983b23dfa00bc037188a1a2400b85d5031a00fc02e83610d0e197432d80e1029e2e9408487cb05d206c41f983af076a2bc4abf8f66836300dc2ea805d02121f2c174803f188a1974070814f0cb61a1c07684730df219040d881dd00f609eca6741dd902606fc3c685a2821300dc62285d5007e1974070814f0cb61a1c23983f7021214740d8807b299e19e40ee41b1806e00fc0f88023036104261fb805d007e01f40f585ab021207ba1b0c5df00ba188c03e435f8956251a1a5c47300ba1be401f912b005a144497a42d98dca0d2c97a427b8cf2209a0d8c687036107be7b388e304120fb20d8c209104d0386239805d0df2023489580e0831b00dc00b85d50d12311432080ed0d0e197432d822301c2053c5d2818d16a645548c785e325ea176c5788f471ece285c5158a290cfe0dc20c6c0170cb6197434380370baa09ec43b82e903ce07bc28e82fb05ee0b642f181b1039206fc97a855703190b66045806307521bca13dcba5002e196c32e86870d1219342f192f50bb6111c7a38f67143a0f3415c83d30672285213bc19511f60acc47f41b19c0e06c45158a1d106628a2122c4bb01ad05461d28f7e821b241c4818361124d0426084837306f229ba084ca1906ea28aa080c0132669038604685ee815f01ec88482d880e311cc0568c2b015d005e239807100ba1be401b803f0d0e1a242f1810910ee038417882e90d5e1bbc0868151029e09140f1802d002e07dc0808277104e06dc8e981ed289109de23986790ef65702122c03700e200fc3448687021204340a8805d01c20bc443b807d036e06ac0dc8858821b017407082e90d5e0bc443b85e3007e11cc08681e3005a091405e80cf060e10743c083f30cf20ff2122c1e300ba0384178822910ee178c23986f903ee09140ee83ad07660442122c61904f5043602e80e105e208a44898877007e01f47e8810d174a231c45f410d8ece) (q (ReplayFast.packedGroup 6 0xe7400f40ff8c321c62070c6790e31024603a8687229d020e5c48b5916d22d2c18a801e80eb00dc032803f08e6017437c801700563e6c489807507ae020a03ac03700ca00ac00b803f0d0e168c0fa802303e622f4171847300ba1be434495011f36311432080750cc6038497a82090e920e343638497083a19ec1bf8f57031a285a03ac0370056005c7e88cf100ca00fc7cd891308e6017437c843900ea04d417440758cbe00dc032802b002e1a1c4b285a303e622f4344818f0c9a199403a89570f922a1c55a8ab7156244d4328407592ca168c45e950106aa0dc40c68373070201d2041d11500f900ae239806500ba1be401b803f002e31142ea865d0d0e03840158083228616ac048823d03d6090411980ff07f20bfc1da83b3044a15aa07fc0370d0e11cc02e86f90c8203b412682250cb6089c1c882fd040d02463209669044a4914011808903e22b64128838706bd020e015803700ca175400b868706aa19942d3809114fa0424041823d04820fe41d783b50cb601d2041c0370d0e00ac2ea809114fa019401f84730c8203fc18382f7076a0ec4341805d095603a4041841302fd0426102810881ff00dc00b8065007e59a432e86870baa024453e802b0b4e11cc02e86f90d1247541fc95030666008c97a80ff296e125c24988c081ff1af44129448812300dc00b865d0d0e00ac2d3806500ba00fc04881eb03ca0ce407f8149069600848cb951111ee242c491819b0f36076481041498e920d1c1c840ff8d0e169c4b2865b006e1a1c19c81e5046607ac11e839112ae03fc48b808b03ba26b2048c65b006e005c032865d00561a1c62285d5007e03848a181490d120c1c04889650b4e01740f481af05b20e420d7c473006e005c32e868725ea01941048307228600fcb34802b00ba1be46228641076e0d1c34194b7086e124c0bfc5a701d223020a4c65b006e31142ea803f01c2024434389650b4e0174344824f03d2079c16c80d5095603144604091807e0bdc16f824f0e920d4c1c79157029100ae01b8c4500ca175401f865d01c2005c34382590c9a088c384802b02fe0f5c04881af07920b4c6768c7719fe16245e941af88e6017437c864100e60894ac9924502e20084951409187ae02420bfc0370d12540462285d5007e0384239805d0df2193413b82c902fe1b1435f83c9090d05fe32d864108e6017437c8225248a00840f58399072206e40d792a30ade05fa17ec347296d0b2634386412cd208949228021004607c42559319296e1d2427f87790702245c7ab818d12760ae44a14277806e540462285d5007e0384239805d0df2190412881eb046603b432d8227044a0e44a5b846922d6225425e86b284a31a1c3209669044a491401181f10956196c113831b296e063427f8381128d00ae01b80170cba1a1c2ea806504461c2401585a3006e00fc02e868704a207944b2827704120084a884277806e1a1c4b281e50d12196ca8083550cca01d462285d5007e0384343837d01fe27744ec89e112961e240c6425187ae00dc048c03f08e6017437c966900e601f2015c6870b4600dc00b865d0d0e01944b285d504461c240eb864d0cb602440f581e50722255c38c80ff135a27744f08711005503fe97a87290695024632d8037002e1974343806512ca175411187090d125404622803f01c201740f492f50412138c38c8251060e0b644b2839107320cfc08b8f7f091221cc3fc8091000603fc78d4251807e017462285d501c2093c25586e505b2257c07188c083d326b44b9831b03d1093e0f8839100460d4c39492f48447450c107c24105be0f84072833c83df12f405c92ca82ff52dc1a3959282a312f4a40407381c601cca5c911480cb00dc00b8c450c820194344817f049e1a1c0b081510cc603b43ab8749041e06140f7420f844612dc27e9553248a094442e41ef8c8200dc33187490eae03b43748c4505fa0b7c36393dd09fa15bc92283770aba211a0a8c037002e093c343817f03de06140a841ef8d0e05fc13b81518b5611cc01b8c45002e093c34486ed00ca05fc0f7865f0d0e1904215820f082a09440a881f3242a12f42ad82e301d6200c3638289870213fa0f7c4b72aa609440f742778d0e05fc2d58037002e0b7c32f839122ce093c9ee86890d0e05840bf8065188a11cc0d7842b095615bc20c86f122d619ec1fe8f57150a0ad452e424f80ca1974376803708e610ac20a890f044a4bd20f4c2b91ead05fe3448065006e005c622864102fe07a433180ed0eae1d24113822384461b1a113c473096e13f42b392450aca006426c41e9806e005c0bf86870d12019437681e9044e093c1fc830907660894466424f806e005c032868902fe1bb40f482270c82093a113c65b049a1ba4239864105fa0f8419883d1044a15ac922867f04ed07a6144806502fe1ba401b86870d121bb4113824d061e196c01b824d0c82089492281e90636242c18288cd1eae46dc8d8428982fe1a1c34480650c821bb4113824f844600dc112846903d1093666b8288844f00dc32082fd05f20bdc144865b040e089627e8530840f491418d890b03bb0a9c8d88f5682ff1a240328017006e10e432e868703ba05fc0c283f9076623320c2c33119e105fe0ee865d006e005c22b86ed00ca461421c865f030a07a4466817f077205241ca418588e60bec17b82df27ba) (ReplayFast.packedGroup 6 0x1da063c01125ad02e61858840815f161c62940918dd6456a03fc0b9097101ce039812b0246383a03dcb8b153e2da2039ce551f860484852407182ea4b02032d07f0b02420a01bc11f1e19004601b91570d1209640088f4904c237da015c02b1e8e098472a402b84be09ac72340178932005a00fce610b02397200bc0d5098d004634280ed002e007c3738011006e00ac23987470eaa008427a805d0df2114c62286410d8e4c642948226805703b43438017003e1b9c01b86890056249c32080712a42242c49187970d960c847ab87810a12075c32683552d061a8c48182b903d623ea015c017006e007c008805d25e21f2c343931d18861a241f9802a803f03b4239801100ba1be401b803f002e114c6228641003e01943aa875b244e008c32d918f03f1019600f868900ca1a1c038c4730022017437c8037002e3114320866507ee0d54b4185d515f647fc53d8023032a540c493892307f2053436583af1256088448340658d0e00dc008847300ba1be400b801f0d12114c320806514f60084038917b0f96454c1f994e9060e0ed41d9807323a619b418f89891ebe3d9c2a68789124d01ce02e87cb07e60ed48a9917b0a7614d44549517021901c601f84532d06050c1eb853d0a7601cc0da807d2442035cac9406588e6004402e86f9006e005c229864100e1007e008801f006e01ec0118065007e196c0fc81f506560bc200fc68700f611340448065002e114c320801f00fe198a041d51b0a69007e344801f002d01fe03d8065006e175438380230d12004402e801725e201fc0f58083088e21bc7b34083a21e209a03fc7cb007e4b8a03dc4730022017437c8037002e114c6228641244e4914038c4f909ee52dc33140658d1211cc008805d0df200dc00b92f108a6142462286410cca0d54b41875b0d0e175457d91ff14f61bcc03281871216248c493819d23421b2c7ab9425236219fc495406588e62bec02e814328820e6429e895703d6458448b841d1eae19ec03282b9056a25a2032c96d056625f2008c0170f760042015c6e71886167498e891b1666241c48589270d0e0daa00fd2f108a629ec3799197121623dc1e38f052366296c08f84de802300ac01b80170c825a0c00f84530d121a1c62284730cc6058407692270022008c0fa8cf527a2212200fc309003d00ae01b85d5002e3114015830905fe47fc3d58a7a805700dc2ea8017188a007c01580ed23fd00ae2158017121e29ea00fc4730c820c3466b942b0d120a9a00bc037188a11cc00b8065007e017437c802b0d0e3e6c00f80710b5601ec0c2807f047a0fe41da83b3015e07b42b7821e80ff19040f98fd1234a0dec255822909fe4c64986407b806e1a1c2d5803f1f3611cc02e86f9188a01ec3bd80af00fe1b1c25b94f280ff0b8c3ab8391077207b203dc0370d0e16ac03d8241007e3e6c489847300ba1be46228311097a078403f87570e921b1c27e81ee80ff08a496e407b806e00fc7cd847300ba311467881f305c601f407487c1097a0b740a84071803e00dc00b802b0d0e019403485a7021201c40c2807b047a0af41fc8a61075e095203dc1850d0e2ca40c2868703ae19040f98fd1117a46941bd838705b608a40898689029a2b6438e40718d0e007c08485a700ca0244038830700fe2ad4063807b09a613042488082818f1a1c00f8109078501fe03882f7060e007c032805d006e00fc0d04071812200dc00b802b0d0e007c08485a700ca00fc7cd891308e6017437c8c450c9a1994063823d0482564c03f8417083a01ec07087570e921b1c05c82452596140c038818681c3038433d86d91ead01fe02e803f03ae032c069807f08264c445598ab51562298410186030d9a179a063c091006e005c0158687003e04242d38065007e3e6c489847300ba1be46228cf103e63f4418882e327fa01f406380cb083a03fc1c6860b036103fe07086891eae09ec1ba4091806e00ac3438160803f00dc032803f002e00ac7cd89130d0e11cc02e86f9188a1904344801f09560584107807501fe4454188809102e24a8c01381f9234a0e1c40140ff88e61dec0bb80af0d8e12dcb4d40af8c821d241a384fe812300fc7cd891308e6017437c8c450c82445418881712546009c05c81f90d8e06fc3a48288803f007c032802b002e0f5c343915300ba11cc37c8037122600fc7cd9115095625942d18083956a1a94503401f8d0e168c00f407585c61d5c378401f806e311400b806508e6017437c802b00ea020c3438965003d020e01f8f9b011a04d404182e303c61e9c0fb834502d60442041c135007e3e6c0fc8399071e009c3ab83450c16059cac9401f812201d401b8065007e11cc02e80172a0200ac343801f031a020c0f180af005a033c20b807b2b8902be3a1838d1295020e01b801700561a1c0328689012201d401f847300ba1be416b818f1f36244c32084ab015e01ec88a94cf07360d5433d8082815f017423981c700fe46dc460841322821a0a00fc09100ea00dc00b868700ca007c057807b038e07241c680fe815f078c02e803f08e6533c2f580cf005a19e4570401f812201d401b8065007e11cc02e802b188a07e4011801f00f6533c2f580af01c2197c21b401f806e019401f802b002e0244239805d0df20b5c344818f12261a1c1aa8519038e072407f8385150e29ac5588a611592)))) (q (q (ReplayFast.packedGroup 6 0x83c1748df285e7081c1598011035e4bb40b391f305e61a4418a8f5685e707f410382b3002206bc976816705e60ba418242f3868a0acc00881af05e6083a18ac59308fe21e443888b910d63d3c7a48f55085e14aa159cd5f035d08e621a94ce835f0acc01e93e90566540415991e5007a06bc0b380ed1e8e0c5402e8201220a107ca6f940f1e661a7435482390c2e187c07194e50956106c380936707ba1abc35e8f530eca17245ae8ba306da2daa18ac167057a081a164c7330e6a4262159c1671be607f416482b30eb6059c0d782070d223d5c2c98c3509110b26159820703fa06bc0b382bd220a0b2434e42b382ce37cc10381670566237c76f42b380720acc10341fd82ce07f46f942fda0fa37ca0d7c2fd27fa059c0d78df285fb081c0d7834502ce0c5417e91e5287237647278e51093e118c2e0933a85fb0c5410381af02ce540417e431582ce3d1c1368f5285fb37647278e511c96118c4648482840f059c7a541af83fa06bc0b38f4b040e3a6c1a2801105e600e4159c16704ab118c4a0420782ce07f412a8f4b068a081c142c26f125d081e01c84630566081a12ac1fd035e0d140b390911dc6118c12a801105e60c5212ac16704de428a119c4611dcd07f60b380be835f0d140b381af03fa09ac7a39439093e00e404791270fb62314231801112cd07f60b381af007207f4893896708c6565c2e28f3283fb059c0d7801103fa081c7648281125d081e01c8463040e57ac3ed41fdac5a428a0d7c16704ce40fa0b3c1af23ca09840fe92ed0262004412a81670d220cba0b3c1af03fa04c4229801105fa089c02b803f01da0d1462885a10e9e08ccadc8167088242cc29a81b703562cf435687c5064e56520fec26105fa06bc12a81fd0402479410f41fd84aa098417e81af23ca03b403483450b420a140a1943907ce0d7c24f869b038a054c0fe82630bc907f623181fc850b06bc1a285a104aa09848f283530d721a6c3a78dd308a60a14241887310e2213c88b943b0002101c3ed85bb093e08a429a4353a3ca00441a94255835e098412a435f80220bca171c45f05c50cf661a93ca85e7114c3a785a101da310ca5782f328824af427c84f704521f1437d94b68593168420f8143059250e41f387532692533c24894410732184c2f686ef22d61f12197ce051c0618f41438dfd06532ecc4368fda841f0d143a983e72872050c2d080ed25da072459e80e52a1650a4975820f0f890bf60d791e504c20cba173c2ed05ce0b9419486ab0f0906be0d793fd035e0bf48ca82632bb10bf61318950835f06bc1b441f9801a3daa0d7c1f902620044976833d06be30dc17e81f925da04c4008833d06be0dcc34881af06c2380c6fe85a3095612945d08e0486e707e4976813100220cf41af83011bfa37fc22d8df686e317848c6436b88c650742728fd710e107e60fc836984c237ea0fcc33d06be0da40088dd303f2380a1b0c58d06c10da69aa835f91be0cf21a9c26320fa54e219ec33d007a4fa49b5434b8f6e538a1a3c5a315410d1635080110d3d0cf62148df88673238479f4335a2964b448a7914326150cce0068e368663003479b432b88c6117c6f1432588c63772190c5c107a90c7e22e95bc8637164c38187a3234d0c56aaf9096861f118c88c430d894a10ca183c3071e990c267a78f551ea2116c7a443079e8e134478443059c9e394c726845b1c8d0c060068e6685ff00347b842fd8ffa089c0fd41f783ee1ff217bc057083e335cb0142e9a9ca00e4202885110ea0ba48508d0521290ba601c94e5285e1012171c4632d4101ce2ba8073058d0b762ba84e527e6000c8eb42d7a126160c16b892e85b744147aa404f88da15e4272922b009e2214318893e809f0574272922b02522214446911710d624fc4079303009e02942a98635034a01443b683ab07890b663108dd885af05749c642d3801a391a164c43508820bca15ec00d1e91091622f82448573425c882909a856b1ce440a42b3ac4a50e2128c58304a10a9ea7f84cc851312a4050427b801a377213bc001258909ce1218c6c84b3119458f4255a3ca37e2128c3f50911093e43891172ade0004a3d424d894a4a849194245a6f24cfa104c4a526a6222c104424180a61194919831925c2199a116c4970932044a113ccad15a908861108fd6844b00347b7422380c611d49018d632b824992110d13f0a9649ba10fc00d1bed042e318810a841f4af41c9420989ca15cc39c8516802f009c00b420788c65832102c155262d080620f911a83f355bc0fbc001252907be01e841f0cf907b69fc8f1883d7049401c83ce83d304ec229809883cf1c843be872308a107960088e0283c711d4031876b08be160443881b5262621ac14185e123da505420e41e1aa3a2eca0eec5a919d1076621691e0838f097471b41b588ea018c2c0846b0ed621e44389313117221ac2f08bb3083a10c413941b190e23f6a0d7c7832a4a05ccaca41a186f20dbc3cf419daabe41a20cdc0111ea90656023818d852250ea0c2c0dd0fb505fe0878111070604020b8c20116660234228416b99ae52420b3c07904590586099851282a3226c63340178026005a03ac5d500e905368a1816082931c0421340b9860202e208fc4fd2631043622e856880ff13f403f40ff8b9e0c92070c665170d035e2e0843c81ab03b49cd4077807e) (ReplayFast.packedGroup 6 0x574c7c790ed103e3eba1e7c035191a478c1e794bb027e465404c800f086a451c14183d52c7238321eacc8d001a1a5c2418e0d0b9241a482a9065036a41aa1e7cc89001a24341ca8fdd1f964f2c0f18fdf0d2e3f621cac4f124fa174a07bcc89291a02a40ba939908460a74519800f29762ccc53a80f709561fba07bc00d21863f2c07b927c864310ac2558b7e81873604061431da51a0bde08b80ae824300d419040c381863a8c0088f8508c600d48f1868d1f05030e061812107e63aaa170c48110e6221c275935d20f10a3e761881f1d7106567538e151d3104865e780c3809a048414782e122ae030c77c8ed11c2a3bd2061c195072a2564a7580c285c343e453b8ef6851f1a4c7c24121832a00d48f18121072a3bd20cac46308c23be2090c1212796469c34b90fa824321c488b8f87032a3a8a061d069032a3b42026c0c300220a3c13781c305420bdc02682e1002200d409083bb20550b860618011051e070c17b804d05420f3c07680c3051e0bdc00881c3009a1a34150826f006a335c8f68b4702a605f42fb82e1063a4c7c3e687df0fee06042dd8f051112498c5d68f9e879f1124090c12702410bde1378011038600340ac90c0851f030c17b828f07aa0f3a1ebce2b2bca38a21eac159001a0044730845f09ca507443992751cc90f3e00681591cbd0a3e00682a100224dbc1e783d51cca38b48f6815302fa0a3a1eac3cf0d1a4dbc00683d508920f5c73143d58d1a0a848f68b470116004422c842b28ea158433a9244879f4dbc00880351cf6389c3468e790b820f542cc868f1cfd0bde1e780c3002200d417b83d1aade379a17bc0350b0e1294ab7936305ee331a1e7c0c3002200d46038c031bc239ec23191e30d1e39fc8d3826901450c1631e84eb02460d0400592aa81870fd41e780ed07a2104406183f3081a0c12209d0332b423fea206c3f3001a00d4209840d116e1ff2209d48d1ee1030e208803507e6030ca04903681870034868948d29120e7c87e8fe901865072208cf851f0e00347b58411082a104c34a8f81070e3e22209d0232796078c20944158822522c56c918a88271a5481344119f0e003401a840d0d2642fc21293cb1c2a560443a90550b761a543d98daf218a32549cc878329a642f2206d48d07fb1a4c1d443d187ea0f441f98e0287a339f41e88e2708c200d44b8946287a311840068e5f031e523431e83d110e20e3c24043f587ea3e1c5e78eaa87f31ae44a243f588c200d43ed8a7701dd0fce230954887cf054c06c947887a7135c3ff87ec879f0f3c1378035001a397c9bf8e66879f0f3c13783d31c050f5e89e870b11610f4e137803508c218c407a93cb10e21ff41e8ce27291a522473b95c71c250f3e13786b9006a251413786b9006a1ff431893cb10f222e4b0d80352b2e300c06b8de0879b0034733881f1c6d0f1622a80890dba191c2398141193e167442281db0e1e12dc24a43c381ce281a1e0c117028a0f1c0d443b58af63d3a1d8c0e713fd0ebe1328f3280872d1c21585d9008651d206dc0db1aa10eb61348ae486ef18f41bb43ab852218c423193cb27a621cc43880091036445ca0b825b01ee02921bacd1706ea34ba157c8b5055d0d66134905481f713c407d414983523a5474e83cb1d5a166c8e18359159504862ca803102424942066d46310e61f8460f9250810709b46fa404388a611d4031808b09ea12dc25f84510c861a04972910b23da1d542ad839d01061b4c0668149089e07cc02143a988560ea207dc58302ae046c07d43a998222914a3a82fb05f24b521d3c14307c616749ca43a5808e118401893cb0a1e21c406c9117260e070212cc4f104b10e8e0068e64873f1184b04439d89ea12dc2ad86e30eaa14d21cdd643055d0e66a538f2e872b29dc87a43938df247fa1c8c4a917d90e3e2bd89ea87130c6c7a24071aaca01c21c3c1e32375001e001800727690e1672981e31c990e0609481231e09084e284838084234cdc23a806319ae022c15482f9042608421c1c0df1e3d084620e895f04210e062c7900086ff1564341423388c608ca1becd2106f709b469641d984da3732027c12903b2013a1a4d11706910de60068d5086ef0a445d943759a5a03d468e437389d6351a1b6c5092cba35221b4d6a91a590d860088d5a86bf536c6b643538946353a1a4c15d020246fca10432795aa11d4031808b064e0d0a197c38f065a0722193c30b01a610742fd863b081905c61a6872702e10c5653b8dd2860f182486a407182ea52d400d8d0f08f214043f38b3923d21af403843059e5e4ec43f0887314da500207dc0df0346202440587f90f664d7c07d41d98e622052090c7e30fca1ecc40680df1f46519c0d1407388be15d4abd404da3e205a4927804526de056415081d90d1e0034018804d219a04847e6404d801a00c4047850908be4354026807283b300348f8816926de056400890c91f9e1c7c68441218242076217bc7310c4d07662c6873103b21c6a179c0111c010ba6148863d0a02325c0898153067e405497e42b388ae052c04c410189ca24fa05dcc9727c202ec0808fd106921522113d36d054250aa107cbaf26ea52a2103d4892a462e4a0fed63907f628ea0d7c00d2101059e1598167035e479422b9191199e4bec08b83071e9506be1598011035e4bb40b380ed040e07f4179822705ee)) (q (ReplayFast.packedGroup 6 0x1aca5393a50292010499e8f050022011c7948f2f0c7a4f3a0a4d3a500223c7460e8f2e80d7413c051804d029247e40358f2f08c600d48f191f90d1a3caa0a4c0c100d747e47964007809a028c8fc806b02963a5c00880e71d56115423081df032a010497b933d022e037c0068e9f08e21654a31800710e621ec3fc880f0291077e395882d0ae250fa0cac6930329052e02680a300d6052ca7f81978c563aa20a5cea904d23a62035c04d014647e4035801114ee065a035c04d0146052c8fc804d08c613d422a8035032e077cb56946f24aa01ac2b887d902a6213c202849f0a6e14d40a288eb1e5a1664a2a41df806a529c231940d109e00d42038c2f1866035a0d0d1391e39065e01a8398829703048fc80352d5a23ba097c4550282211464f859d09ea022423b91830e1e0f140cb40a3809a04bc05181c300220b8c0a581df044e0684762945f10e61f849f58bbb024a1d6c77541a18386089c9e5887310f21f8444793eb0d2a2eec3ad823b2cc63b1c75e876b0341094e21585a9152508ee2c184ce844f00447608eff279621cc3f093eb177604943ad8f5e83bf114c008804729d61a540ef933f072213ec79793cb10e616a4b0f41df802229dc81690ff288e46ea0a5c1c300220b8c0ef848310e621e43f08bbb111e4fac75281c30eb61cb47ca80110d2a052c7818eeb03db0dbc18d414b83861a543968f950af6052c75641df9f2a077c9c281c300220b8ca75922d02a61d444ac86010856089c7a186491c1a085c2dd8fd103d9089e3008011006a56049e5822710e621c432485a1177618248d49527172a152c334893e83bf3e540ef81c2844f114c9e588731776587c29283a483bf1804008842b1f1e180401a9581279621cc324869517761824a938a9882e738546eb414b8e061dac3ce412f809a028c0e18f95002204bc75586011852114c00884f5006a56049e588732c3e2eeca93842b1532243c32b86090c0614b45238a9708e2094a097cf95038630a4008846329d604bcb4a92b5006a101c02384630c0210ac0a5814d060e2a620a5c035294e104a097c4630386114c27a859d2c3e5032051c0a31ba504260a694ca8147028c53b82f31c0503de231938d28f20f4c91640a3814609bc6e940a384de00d423191e30212075c07b8c13181e028c24140f78212075c01a846323c6011c07b826f0906192411787d127a621c40ff8323222e08ac9168811081e1a3460d410984de00d423191e3090638343e885c917ea028a060c63108c24f2c43c88b92c3621c488b803523c6207c0238649045e1f449e9922d01820c8c14a8293224103de137831481870d045af404d818600d400680f7009a00440ac90c102120eec8644109a3e2054c006815900224dbc0be8449268e3f3a026c0f7009a030c076812f029604242d28add0956500a097c0ed009a030c07b814b021232240b988b703be04bc8ab822683bf003445b90d12196115c979811703bd089e006812f08ae4bcc667811703be3d7c132905683bf003401a85752b6216ec1708f0c825f003409790c882e7030c076804d01ee052c08483fd006a0e7c3fe414b801a3dac3d6814b021205cc7c2845725e604e4349832682e72e4c14c847515aa052c044817303be115c04c810508a21a4c31d8b4683bf1f0c833417385663e120a5c00d1ed604241fe8f8482130034084814b02e611240ef83cf05664344add87e91f9d077e224800d201e0bfc53687e91e1905ce0848035063a2b545c982990212052c23c808902e6089c11d8b47257618ec7cb845725e6198c228838d057e155c797858f03be3d0a11dc6931f2d089e1f9810882e7018c40e803505663e9c057414ba91a4e6421184ab001e2a449f496b68213003408490c12186455c82a8e150d2642fa084cf8717260a641418479011211847c284570d262d1c31e85e10c763fbc22840f7801a013406180ed01ee056411d81090296247c090868d2ba6431a0a5c47b02b21a340a593bf0876089a084c23b02b247c400690bd021218dc0b9817b08923f2c504945e847747c40ac800d26de060c084891f02421a347b6414b8c9a1f4a084d24f00be007400782a102b247c46718359251a4b6c34781f105460b1207bc04d018600d407b814b02120c741f983f4843717243df41b380c611d456a834301a62014382410981da323408483ad277e4a3421a81391f0e003467180350c624f2c706887110ea16ec3d98bad1b5e48ec05680d3073642f4ae38fca821300d464691e301da086c9df8435072a3e1c94693bf086a00d48f1800d19c619349e58e0d10f221d42dd88b90f6636bc8a38c2b015a20dc141829902f2217c11d923503e61da443b960b021209b485641098d2e04242d3876303660fb21cac00d121a0e547ee8fcb00c62b541cd80d30685086e00685d3103e4f2c82a90651e7e078c34b906a829703dc02680c3006a052c10d900f063a0f541fac2691e850f56876881f1e0d086e01a83cf063a086a1e7c03505ee226210dc3cf04360f3c01a80af023a0e0480b43cfa1da207c1368fa88297030c07b800d009a03b4671814b075a3e1c01a84612796383443a85bb0f662eb41e743ad9f0e207c79d414b87aa0eb40a5928c87ab00340be8ad51ed50f3e6d790b081ef01340618c8901ee0f3c1fa919507a90fd602680c301ee0f3cae9890c87ab) (q (ReplayFast.packedGroup 6 0x6840c28e53201630a47ab85990022052a0c2c1a1000e00d40c281a7294e3a6a0d3ca771d750616003800d1e92001c03384f508a611e404584510c86118400880ed19ae2b540318d63083a0e7424f81848343019c0038c431e8e09ac6f940679b02019a0cac46308be10020c4c46108be4282064ca6d0ff9019e0038f4c809b07141f381c8809304ac057400781da0134003804900ce0324265416b88aa13ec09d933d12fe14ea064c04d23f20122033d3fb08aa022c0ac806308ea2e4c56a8c2b11260a6403393a50132028c0c480d3220e51d430886930d0231ac22840a39726233c349804a80cf4fec23a889302b211549df8067031e05ac051847500c630ac56a818905f60b940698b33019105ae0c780e702d60fd47cb416b831e11d40318c2b166605ac7b196ad13fe0d0478b416b88c22b5401a881f0736227c3ed80df0ab63cfc5018a070c4a042626a8a0c814711d40318c2b15aa063c0c482fb05ca2ccc1fa80a281930e6c051cf6315aa11d40318c2b03120324b5689ff06ba27f2033c455277e4fec0ac84751126019c0b5806318562b548fc818902123c840698f2d01460aba0b5d1df1e4204240518873195640e413f8ffc8213596481b40a3909e06841328ff880cf4fec23a889300c630ac56a815900ce1a5c1d4854e80cf2e4c467869700971a045a34049800e013401a80ed009200440258067001a028c45b86950f6a1204439887910e21f8442788b9111e21ac2028407093e16ec08493eb022e0494b3d8f58821300343da8011116e39847338e690ed657bc3498e0f1cc6092c72a83cb0f42180ca4140a380ce012c00880a30d2a042444d814b94da051e008848110e604865dd87e10eb659e49f5410982120e1c0f591bb1ebe45144394109806a53dc059c7e1109e4fac2028407022e049424f85bb2cf63d9a051c067031e012c34986950f16094a033c04b002200d403384490146003434a8693084a02cc86990cf21961834084905a8167004445b869508a6120c43987e117764fac3ad8747235232841a88a9d14ea0d8c9ed8f5e8147004403383010096019c34986950145007e734801f1c1e18f426440a39c0a37f42c080a3041e37da051c2491cc5019e0258011006a019c34986950752028c0a8902d08be38343ed82c704d616ec24f81172cf6405a051c0110096019c3498695075216a421594751e62114c6558ad510e60adcb0f407ba06a38547fe406780961a4c6f780110751015670f8e2f1c2a38aa025c0550096019c00680110b2a29b424088730fc22eec9f5875b024a3d62033c00d009637da02ac4f508a600440258449137a2cc42ce80a91a1e471c29a829d19b60ab2025c01119ae010e34980428093001c02680ed0092012c00680551ede003401a826f01ea39845ff8e6708be1efca2f82a108f6227c2dd85c910e6398c71b9275046a13c470793b5008a02cc9088bad04da395202ac0ed009a001c024804b00f638040338f8d17c21efca2f85bb10e61f849f581251ec63c5c7c985c51e822eb402a8f97054259540b5405588be517c43980550f7e3e4c2de8c5f18b63d8c01a884f080a1b5c0c78509070e03347cc84ed0ea61cf4b56842b01ce2b4a033ce0119ae3e343df945f0b7621cc3f093eb024a3d8c60f82671e8208fc5d6964d24220a64033407b84de01ec0a3845f113e37fa03dc68d01ea09bc701404b80960894025844900f6048413780a2824309bc7408e61181a258c742826926da38f203dc26f0d1a0c040a381210d1a18c4137814b103201ea0a5c23f0d2e590470282830651051e1378dfc82431a3413783cc8147117c2bd8249163a398a03dc07b1cce18dc12c8e1a80f720ac1248e0e8097012c051807b1e5903369e5863d270d028e0ac869717260a0c7c68f9900d63e5a025c03504de012c1eb807b82b20ea2025c26f0096018c051869717260a0c03d40a3a49e18dc70d8e850d2e2f2c0d8898080f738146fe806b836a3f6a025d4891bdd012600680491ede00341d04049809201ac003804d01da012c09080cd2916028c215818f2d5a039c66b8c1f00f62b1c0a58146819b11840768231019a05f401a946304d621cc7b1884f24365932066c461019904860258e0080f71cfc7f4404b800e03b4024823119ae01ac23c826f01ea380c15096550d1a0a9425791ed0a8202742ca80df085651d42ad8563159e2cdc5a58b8d06760fac0ff807b0ee10126006804900963dba024c04924923802051c68d1f2d012e006826f04d238da024c0ed000e01ac0318cd708f2027413780f5114e0a84346910d23da2d1c71f83fb02a617dc2578313006a101c42b87dd10a620342ca80df2b4a10ac09081a7009601245a68c13181e0a5a035c007009a03b403580a30291052e031847905425954346910d23da12bc5a3817d175a0b7c1ef917d0b625144355966a82933cb41378dee814713d40ba859d1a0e02a49cc8d0f17220a74007801d008a4b6c18883e927760364196922324e501ae003800d01464dbca46806b1edd028e796844904de01ac70f868d168e45cc715406b84de0f34a468e1f103e38ba003c04d0146001c03581490296077c00881951d55052e9d28e9682930134051800700d605240a581df808253fc99e8ea51d3a03f474a414b82923aa4752821b1d3105268fc8e9680d7001c051804d006a) (ReplayFast.packedGroup 6 0x1c1358d1b06f634a4278845f002232fc697418b8316019c0038195127211549df82691b050656033859d09ea001c07b8d210022114c6d2961f29ed062e03391f90316001c279418b80ce001c40b800704d63462033c0071a9e019c0c2c00702a1055e1368dbe82a309b46ad414ba1da351a0a3c4e5023f4f9c69641099a2e0374ab740f7a98a348206bcd27018309bc6df407f86fa09bc1b4406780ca193400387bd27d200bc9798133022e0dcc28a4065800e5a9c68c40379a5e00e401b404d9f2a34aa01bc0af1b8100566a68007800e00d40328015032a00dc07b91e31c1a120c2e48871222e256c02387d10c9208bc91693d303fe0c8c1158811081e4ed46434037800e019400a81950262019c01a803702823d4c8f18e0d090617244389117009a011c3e88649045e48b49e981ff064608ac408840f19823264a2b8041267a31ba026cec9008233ca01bc00700ca00540ca8067006a01348f18e0d09061724438911700fe011c3e88649045e48b49e981ff064608ac01b881080ff04c41378dd8809b06542418871222e21d470685bb125e427ca2b8bed0c924a1c7df8153042e31848224015800e019400a8131070608bc74d4037881e09bc5fc401580ce13d40038065026203b42ce803708ee460c00a808908aa050464f812f108a114424f875923ea5284248884d245e445c0a994051d35005600380151eae013424f94a110a221d48d3404d80ca001c03380151eae16747a9804d02620bf40a18e9b045e03640e080c102a601fa060c4631c1a16ec32482170fa20a04a6b91a501ae07cc64c404d8b3a52947a38f530e66164c55b4037800e0054032869c802b001c0328037032a120c43a87b3002a04c401a838324aa3a6a01bc067000e01940988015009a115404480ed09ea166c01b80c108ee210c24a87750dba460c0698491239e191c7ff87c503b60ecc90f40c1806e127ca50885110ea215c3ee800700ca04c400a80350706495408f403780ce166c27a8015009a115404480ed0a6a1d3401b8477092a1b748c191f5096e132a01bc06709ea013422a859b0a6a1d143a68537028a225c2a0800700ca04c400a80890f0e003407680c108e200dc8c184510706039c36382ab2292281450383b1140616b42da89fb0856282c30082030bd22294474871714221ddc1ab810881ef402416b909e809b013400380150d16061203fc0f71bb101360038065029604c400a81472ca209bc804403788e213d425b948700fe51fc0c58566802b001c032813100ce00d407685a1006e050402681950fb6120c706849f10e216ec44b93d9276614e488b874d02a247fc00a868b06ca055c2fa95df2c7241120abc00d210e478c842401581821a6c2f685b9002a33ca0a8cc251986515c638404d8282115404480ed09ea327c1758845025e1d343a280c108e211449c984ac806f019c2d0800700ca04c401a8037032a1f6c241849f10e61f840ab87b902a201340a341578a72054608b93eb1be500de0328007026200d401b849f0fb6118c74d411fa7963b9a01bc06709ea019400385a1026200d407694391e8e054423b931d10861254469868b2306054c0ab874d0f720d3c0678037023e47d4215890f0576339436e832d0a660d2a0abc067000e0194a1c815110861a2c3ba8f470b4214e40d687c508561c3454d897715090546098823302961a6c241860110e221d40a3826f04ce445c3d987d1199a23b201bc00d1c8e3b6c01b8047061d0306098800d210e3b6c0609088829704c47298e51018237620a3c2851bb10196033814703d2019c0a380070296019401a801103121f6c24f8e0d0b76050497c8cf9075e3d1a07dc41d0c2a105a032c0650296061c00380350706039c7a783b528de27e475881571d7501960a380070022052c0c4806708a6003401a81511eae120c3ed8e0d10f2127c2dd888f19f23d1c8fc81a12106422422480650ed60f1c07d879f11863ed20d0c151006a001c008814b03121f6c24f8067028e38342dd8cf923f20fdc7a3808908a611d40d092f929361c4c22884fb034e1d54176843e834f16a429c41a182a2019c229814b0022051c044847503ce001c0c48f5723f2120c43d880f0706039c2d48f4f0af62b8c3b583c1201505460038151034d06161c180e70856280a0a8c0670e9e051c0038011029605048ce8c89199e455c2d090b3001e3d1c2208c2b0bb60b9c0a88366828f001c008814b0312019c0a38185036a06c434f8601034106d672682d91c4106c63a78c35090506160088189030a1a7c3008df30343120c43a87b310e2445c0538267187a23b474d4147800e0af4003814b00ce06840a38007034f0e0c0738a0302a31a44215414797260a0c0088189006a3d5c0d38e53201605440a341a780220624655806b0fb621cc1c29005093e1f84a3b81eb1f76092c7a341a1800e00447aa80070296019c0c28f571956078c7a741858022062401a96250e9e168429c81170022062401a8df31e9e15ec163414b8296001c033818503421d7400882330706039c0d881a7201506c60d883f7078e28020d0c00700223d54033814b08c2233c0038185006a0e0c0d081b11eae16648dd887b0fb6203c24f83c1293506c666d849f2a8252820d0cf1f030b13d40088141193e477c859849f04663d5ca5088512cf9052e0088067000e))))) (q (q (q (ReplayFast.packedGroup 6 0x19a069c25d1e75030623080350fb6026467b40a3800e004405180c104be42ba060c0a3000e0304064803505ee4be2064c01104be097482840c18132001c008825f1cb5028e00383f304be3d72046c08d1f0d02661308006812b00447c3408d806a0044064406780ca18e441c86710cde1c542d792b880cb1bd437b8672806f0124005800700ca00dc68c90591a321d6c0338011177621cca2f93cb1b8d019e3ad8d7908be2eec4399444806f01940248015000e00dc0338d271a52082c0a34067800e00540248065006e07240c080d6806f004401b808d1a3a349c68b8d2902ba019a046c5a515ba3e54549806b8c0210aa01bc0371a3a34a40088d2f070e1a5469840378072004403580371b7637041c3808c806f00e49e1812708c200da046c6951b8501ae6bb937f1af90196024800b000e0194035807fa0b23462035cd190eb600445dd8c2910e64f2c6be91bb1ba10196003804900c9019e0338cb91a2d019e01c8161024e55bc69b406580ca35541b68d1880cb03740578d54809b09a46c24049800e0de4005800700924654667896f1ab501260058015000e0124026801100c901360268065a91206b2026d489026a01343ad827d18860b8c0338873109e0374b5d404da91201340848d26809b522401c96af1a6501260768007002a002c024806b0022019403f80dd009901fe0768007002a002c024868d00d7019403581c31a8e345c69783ab1a5901ae0a1875b18861a541718d4700ce21cc438884f1776445cb5d8d1704ee34a2033d3cb0902371c2c08dd080cb52340ac83a90d261a5ca46819517260a0c0ac806504de346c4158d2e80cb37340358dce8093005400380490022056406b80110386346c68b84eb08c6161c08f4049800e0122026c1c3009a345cb278d2c809335746a380dd279621cc3f08d1917fa3552021d6652271002e024806508aa0054005813b25ee001c0338d83008609a47b1406782a2010e22a813b25ee13ec04d810f25fe4e8c1dc834d02e21aac35d85dd0885002e00580071a9e00440a8400b800e005403380490086351c0058d75129236940aa930f2b0d002e03f8d4902360d0469981550016357203fc00d00fe05646a8407f801a01fc6a88455277e0b4423a806315aa0d0c0cc82fb01a60b9404689210736356a046c69528fa1b5203fc00d1aa211549df80a31ab6239c3d7404380fe00440218015000e03dc008938f06f501fe0038067008601fc6ba8d651a4234f46d2947702aa4c243ef407f84d6346c68e8d2f1a2e046c1a081550015010e003807f00850206691826f1b59010e006804900ce005400380ed012a354404e804306ea3454040404399ae010c0464095800e019c6a4408d836a02346b28d210b663d7a046c08d1a5e35bc6e38cb303c502362308595090221cc04687e119664faa046cd1b01fa34a2040d3eb0fc221cc1378dcd2aba35ea024c0071aaa001c00a806701020034024808d1a920d4c6a7836102ae34ca046c01105a205648f884491b5a05f431b8c75259236a2024c00700923572025c2651a9501260408049000e0054033804b1a920d4c23093811a6621c414881ea80970b440a8800d08ae02646a8808d08ea2b545c981050d26012c228404980ce001c0248d27012a004406040959a4e36846bb8dc108c20bba024c08100ce005400380490022025407c81c31a4103e607c801102524e3c68b8d2d02af118c39c818481f300440f04095801a0a8407c8d751a42367c9ff80630e3e02547af40f98542004400681df0b1e03e46918063012a34a40a3c45f028d03e6094858f054200449ff87e50fc244ec43981a7002200340be91ed2ca636b2024c067000e03e40248d751a42596c0b04049800e0124094858f02ae34bc68b829103fd055e0ab804881f3019c00380f91aea348401c965b015d03e604e808100ce005400381b501f2055c0af8c371a52139406641578252480207cc1b502520034900948b1a45012668e8039009102060338007038202040ab400b8c7a0a4497e87ed0ff2206c00580f882af36841598156810307040038067002a06940c58011010209b40d841d988c606120d8c067002a001c0d8418b800e005403381c1034a062c0ec81e71a6a35bc148858f03ff516443881eba22e50ec00080ae83cf001c00a8067038206940ec918717b2350a0eccd371afa35d4782846309d60a4431e882106090696006818b05a20acc0d2815904da36b20d2c1e7034a09b46b641a583b213ac2c7800d08c23f8c6d6835f15aa201c4428153162e06920f3c26d1af5078e24d93ea83c3070c68e41c1800e019c0e0807f802201fa0efc0111a3a07261378d7a838307046d0826b1a4d07060da81c11a3635bc01c8461278507062c781c11a0634ba0e0c4611a1a12020dad69d1a3906c66ba8d6517b225220d3c26f27d636fc38f8dc48317062c6d08d77023635aa0c5c3810ebe35d20c2c4a526e105868c58dc11a8659846be4067802a001c033818b030a05840d38819035b070c68c41a7826e13ec00884532166328417181a71ebe34f46d28f67155e18f414881e0834f114c65084fb026e42cc008826b1a52345c6978d31034318f41488328832b34a41378dc4830b001c6a78067032a4e940c2419583160054003819501ee00446d28f5f1aca18f4ae388710d2a3f6c7b341958316) (ReplayFast.packedGroup 6 0x21e22e832480e7001c0398087147e098cafb4087951201ce003932f000e01e46e98087000e087c8828dff08c601cc0518087000e087c02e8def08ee1be411e809f09ea170492f91e309060a0c000887310e2213c88b84032706028424f8153010637b409e964d02fe02eca768539285a16c41bf40a3800e01e404380730146441471f811f000e01e40a88dd72afa54fa0a8c46303f6565a08fce1f1baa047601d8ac481470ccc224800700f244e44288875001a561c6ee408780e6021c05182632bf20474131811e829709d413c9050828f09d47fd411f8262402c82382332be1047613195f9023a28fc003411d82620474238811f0282051c40f88f8828f0a2c92f881f0c62001c01e8f3f083e533c2f0932904f24cf47d44141851e207c6428c8300a1047e003803d120a3cca08ec00d000e032601e80c8821304ec29d40a39512021e00380a3147e380c0518087000e00fc039821f08e20424139841f2692533c25e80e90c1e2eb2084c00700f237fc6e9829124bd03966ff8e151be1028e003932f0105021e003807300d2021c717815f0086390a043c81f1be101ce00381670b3a03b4051805d08e21be4043931d012201cc1f191290286038c0729115038a41ec14d85f72aa6085425b856303a6076c341409180ba03b401f823d0f9649849354073800e47940394087800e059c051805d08e21be4076859d0122107c12394cf0be6021c1ec817723960efc1624091800e059c051805d08e21be4076859d021208f488f87cb24a604741f181432c82071434c83bd28720244489411d800e4794041411b839e54a428e94b8821309a400391e51be104160b38f2c8203001c07ec1671e3d03e600690830c6e040207bc58707e1028e00680a281bb3f0411b90a081af015ca5a84790306451c8fe838b05510326482903d04f24122051c00723ca37da039c26d2689013634a85a2806f075c392402f852219ba015c5870b2a389a00fc87910e222e488b8220802b1a04228400b95fe096a003c0730192028c04e8007003e005400580d700560034026402b81ae00ac00580c90146118c01b944d29fe00bc8f1883c81af00ac00580c90146118c003801f1b9600346d68037289a53fc01786531b1901360e18d2329fe0132064c0071aaa0324039c26300e5034e06988728193028c2318587090221cc01580c881a7213c285402b80561a3400a40c9909e01cc00386c91ab101ce00380728183232424440a3803e001c05182b1125100ae003802b1ab9028e003800d1aa200ac00380151aba05646994049827613ec36d933c800f001c63c804881330f4473d408199763ada024c04904c6001a024c01f0092001a015c08104c600aa035c461252a00043ed402b801600ac040809902724a3403588e6813300ac00593fb010201ac0a58d54810301ac039c01f1ab501ae003801f04c60ac40988e0b1d5101261588914805700ac00f8049056204c40358d2d17822ef468b80518516497c006846127964a5493e964510f2000402888b92b2e1f6c89f85c70b7e52ac24688b280d70984024c00d0056007c01b80808057007c0038e0b056204c41308dd2803f007c0068d510022007c6ae802b00921d74060800a8093007c6aa802b0092026400f8ccf041622ec244404981320124015801f00e6028c035804ba2ae012a051c073013201240158461003e120c4388d4f1aae34cc10c8d4702664be41388d4a80e7118402482b10132018c23a801f0022358c56a841d02a612cc241887110d601cc6ab4099803e355401580c90146118404c8587270221cc443801f0ffa129401792cd0052351a064c0490183007c47a40a3a91a012400f8d5508c207dc6994049809202642ca80150d2a16ac34983e48133007c6a4408d8eb60cf2035cd751ebe094469e402b8056007c68c402b84c200da00fc06b000e026404684cb001a004400f802b0146333c85540a38022050497c800d005609c482d402b82824be400682b1006a118470687db0b76127c67c8724803f003401a80111cce11843ed849f0056092ca1c8c43003e3982015c00d056200aa046c06b000e0234051801105fe030422b800d08c238342dd80d319de03247b540d3801a097479b40c98892003448f8f0d023a0b82060c00d04be3d62051c08d00d6001c6679157001a0ac4392408d801a01ac04c8e5f00220fcc733406b80d6004404680a3105a214443a8a6d090502360519157011a032400340a38022023404c8e02811b01ac2848099000e0ac401a80110c9a11849e58e0b1c1a1f6c43988790b76127c36b88b9011a028c1aa875b19f20aac5f28be9050e18f42eb918d1072298c2d7848d0e2a1d02051c0a322ae02340038e0b04ba1cea051c08d000e382c04c8256811b001c9e58879117200d423087db093e38342dd806b08a60ac4008847500c602343ad824b2cf608a40a18535231a17845c98ad5083a4cdc2ad8342811b001c046915712a502360038099051901ae04c800700d6023405193e90082004412e8f42814700d400883f8811b001c705806b011a4fa4020825d1d3102360038e0b00d602646e9406b80220234051806308ea022c00380350c9a11849e58e0d0fb621cc43c86d7103622e41f980c108ae034c0eb804119de0a1c31e918d10721784271848d148a107422880cf089e072c12d82cb00d6)) (q (ReplayFast.packedGroup 6 0x59c2248583090a0034041801f013e1a2c1fb83c70b4e1d8c5b980a104f20c5c82440a19e8e0b247ab409fa15609e4844401f90e2001c0b38449001a118c00f83492101020e0038043001a0324043408189f60422028c0730086013c003805100e6010c006905704ea420a028d10508c6120c439884f2272410c6548ca700a241ba021c087009e020c04f804f010e01cc0038079007a212c0868043010602849df8455251a091ca5d80970d2e01dc08f91690ec6168c94581b7058a1a34312952508fe1c6404088708143001c03c8ea48107010c039800700f2021c027803d1096020c05084491d3e160c18f815e8143001c01e884b00f24794a5d800d1dd23b341048eec8107001c03c803d10960434034897b2272214443a808308923fc434b8f008087021c02780430142027e9df8455013e05fa050c087000e010c9df8455251a013c01e824700e652ec34b8077023e1d8c2d1928b036e0b1434686252a4a09b41f6409fa77e11540c24043800e021c027803d109601cc03c810d00860284224809f001a001c01e884b1e6d0286003803d10964794a5d800d014256d4003803d10960542050d5d320a9010e003803d1096020c224800d0086415a04fc5c90fe9021e0038073009e357c6fe80bb040209ec02780bb000e08048898df680db0dc4522404f810e01cc036804f013e001c6af80a1009e1732050c263048a3a6a043c07300da027c0438007009e357c0508007009e059c13190068143001c0b380a1054e033a050c0cf000e059c22f803d23c6120c0008871222e4cf4144409f809e02d2043c11d1e7e021cb1c845f0c35021e02780c1213a09d479f404f800e357c0508157013e013c0038ea701a63cac7b080870b064efc22a815d2699013e06993bf08aa013a069d3bf08aa034c875409f82ae02840038d5f07f658e40c08187000e3cac7538f6102ba027a0c3c0071abe02840ab8181030e013e7958f8318aa3a9c62c804e830f001c01e944d04da3d820c0c1571e7e00ec0038d5f1dfa0604ab790ea830302840ab9029000e357c77e94c1030e3f840fe41578142001c6af811d02ae4efc22a80d31e4e09147514157a77e11540698f80823b02840038d5f018204740ab845f030215d4ade8f1d048a3a620abc007007a51341348f34823b0304050811d08be06042ba82b52b7a055a0c0c45f1e763c9c2c195bc823b0d5405080071abe53040c38197095207f2060c5c1000e357c79e811d1d4902860418007007a52ec8f2826d2ba63d72041c007007a52ec486406d84c6001c6af807300da059c7268e211c9e09146ec406d80da01cc6fe8dff000e357c6f782451ba501b60038d5f00e60cac6ff85c100da0e3c67b957480db030400380a11abe01cc19585c1010601b42bd847f10e6213c201849f1ba62fc4a1c91130d3237dc14f8090818301cc6fe40a1814202ee0038d5f00e60cac2bd953308fd02860038d5f00e60cac7408e891c79027e51d8087905e061a039c2630176021c03980c1026216540c0818b057a3a6c2388007269212cc01e809f04e60364050953a813f001c09891050466027c799418b80e6021c06081310302001c1698dd9094a08042318a371c6506063008007035e0ae476f805d08e2107c20c85e10522591205dc08700e60304098800702ce112423893490966098c00381670892441480182130d4e08cc252803d280202ec43a827310fa32ba060c087026201cc067818104c603047a8418180e6021c3d240cf84c6001c0b3900304263aec803968d0d9103062c780c08177001c0b38feb284e3aea043c073010e02ec00380cf030205840c2c0070402247c25586970b56500a0c0c0cf0146034e003928d022e01e40c0858f030a062c41780d31d4e3a5407792cd11161b22069c46317b254ec0698f148317001c03c8f611d3a599436441858b1e001c03c873903b23a9c2e0851e8303001c946811700f258740c08f211d2e20bc2c384630aaa3c120c0c7391e5617042c3851e819f033c0bfc007040207e20b0d3bf086a4a3411e803d011252ec04b8077023e494c03e81b92309047e11e861d2429033e003928d022e028c062842100ba494c06c826d000e3c9c067882f1eb9033e00380791d46561c43d880f18ca3c42062c23d007a022492e8085241e031205dc007010e00f4067884b00e602ec224811f123e0cc413f913910a221d4a9d88532276001c03c940702c220bc74e4161800e00f44258079063e3aca08fc007007a212c03c81612272214443a811e82c3003482a40bb800e021c01e80cf10960ac40c794bb0176058401d817f201a1ff20bfc27f02c324cc003415184da4292067c073019e05441fd963909561294551415f9232001a0abc1291e39054679d913910a221d4793800700f2047eac38ea2819f0fecb1c8007010e00f403994bb017612ac2c384a5173a167c63e40bb800e021c01e94bb00e609b4134904a80fb10e417a80ed00fa038c0dc81b703560b142a28567019e0e5a051c007277e10d4946823d007a03b4a5d80770842017437c925305ea06e40db81ab023649ac16283bf0a89028643a887d094a137204fd56b2701021e006800700e6027c043963f1bed021e003800d00f233dc255949f1522214420f8875010e500472f409f800e01e40398cf71bfe1704201885110ea120c24484631f65) (q (ReplayFast.packedGroup 6 0x27e3ea801e80e73a041288e4e806f01ec02a802d031e001c039809f007a00dc02e8471083e4d2425e8336806f001c01e944d001a00da04fc02d00aa01ec0398007010e026620f801f002202741559290810f015400681c71c8d01ce70a801f013a00441558f5105161654039407b800e01546f8803d289a193c7994073868a166c530405580f600e4231802d2786015400f8011010e01cc834408780f60154016846300e600e400f80110b2a1024acb82c7093e16ec08b81252cf6414203dc007003e4ff40f2805580f601cc02a407b805a01ec043846300724f0c79d408780f6001c00f93fd005a118c71d938110e2445c3fe80818002063203dc05500e6015401c802d08c602740418595058e3e5400f833d0e5a1d6c04c4055803e1a4c027c0811c2a001c027801e805b00b4133802d00aa01ec1308fea80f700b404e82d500aa00b401c84630fb6127c03d955f1fe501ee00f80111ff63cfc8c58117007256042dd833d0d2a59ec396807b03da3fb202ac08700a901ce01c8463013a194c7ca4055800e059c0168463013a007c0088055283621cc427807300723e5494e819c80e7007ca0d8873109e1f84003816708c6027401c80730fb63e54acb93eb253a127c2dd8117013e335202ac02d08c6027402a80a31c2a557c79d40a3800e02867ca816680ab001c0b3809d00aa118c0398039003e3cfcac093cb0fb6462c2dd8873093e045c5dd809facf61cb404ccf3506de0e22041c695003d015670a8f94809f4ff46ff402d805a013c003801f27fa37ba027c007003e059c3498007003e4ff4008804f1c863a14745803b0c1a01cc749404f800e007c9fe84630102013c03980550ed63f6c43c863d05225342039c01f000e1a540b3404f800e007c0b393fd0d2a013a02ad26d1d19013e7408e872c62568a016c46300aa021c0168083000e4ff400f402d80e601540438471000e017420f84190bda4d2425b84bd0df2007c32683c908a6075404c8089007a1b8c0168755017a013c78e8b0522c5026602a8087003e387c12e86931c41021e003801f0d26059a041ce1f2b6a389a02ac083000e007c9fe801f00220152041c4630106021c01d8007003e059c9fe846319ee1014428887508fe1a5407b4087800e007c9fe878f1c75020e003801f27fa310c04082651be90206003801f27fa37c2039c449003e001c0b380438d26001c00f93fd00a2010c6fb4051800e007c9fe81e48087001c00f93fd0d9e37fa00fc04304c2007c0038d5f1d5201440398083010253fc231801f00863e1412795868103007c7b1808108c6007c02196b71f0a1654ab78129137200043f9947a8103007c7b18043000e00fc00f85952b0e21ec4078205267a3c5a039c01f000e01cc043882880e7027c028800700e602848828081010f097402140818086007c040906c80e7021c00f80731f09021e003809f0142107c8828099010e00ec23894cf0bda4d2425b805d0df2028c028801f0792115427a81450e96561cb11853c8133014400f80071abe010c1588e41007616540b280988147007c7b1804304e23d02050c01f010e17f47c9409f803e0892040c25120e501460218007003e0ac40824043803e3d4c0038d5f0386001c6af801f1d52001c028801f001a010c1008f6e808702040038043003e027c7c28bd91c0220bc78b409f80860284a9d887b101e21d443e8873109e007c7b181290b1e001c04f805d0102118c028823d24a612ac06c96b7149206a42708403115e4dc2050c01f01023e1204fc0510086063c003801f07461084062408180a2007caa78e0080a30204028808f118902060038d5f0386014600f80511ea501ce00f883a80a3010c0038d5f003e3aa4ac3800d10e6213c028801f000e38047a0803d00764a744258f9280a3007c7b74043800e357c04081c30102010c00f80831e5a025c00393bf08aa4a3408b801f00d25adc039805112623c5c16e8f8c80e7001c0b080a2808701cc0214087803e3d02041c01f1c01020600f800702ce4022039c01f000e357c03984631d5101ce00f866a8087007c0218e7b00a3007c00380690f79010e00f8f2d003e001c8f28e00803f09bc131804312b6098c00f404f88aa020200fc01f00e6010c0038087009e020c028809f05b6118c0398043000e059c028814f090a21c400680f92101027e231800702ce053c2428871222e0284231800702ce053c24288791172003484a908317b2107c7dd826d05223d7c7dc8cef0bc208e2028c043010e57e400fc0730086001c0b38087009e007c04f8051017600346af80c128be21c40648275016903260038d5f04ea2ec476840c180e6001c00f805104ea20fa05dc007089207bc75f95d31d81014604f801f00e6010c0038167009e053c20080511abe0c7c76f8edb09ca44147f18ee6816b597c76b409f810e1154611800680a3001c6af8ec8803f010c0278051003e098c04f945f10e2003400380b50175027e003816708924414060814706d6027a060c00702ce402c0859002817709a4817903c803f001c0438a3f003d027e13a8ff2803f001c027801f220a010c04f814b062e411a04fc463013e01442c1848510e202d688b80a182ba4bf204fc007009e007c882804302ce027c0a3900a813f001c021809d02ce0504041c007008603f200fc073009e010c0288463000e) (ReplayFast.packedGroup 6 0xa4017802d007500be12e800700f200da016d29f1c0500ae003807902ce007c0088449005e38ba014c005003e009600880011d550016012826108c200940218057009e00a4003929f0562059c01593cb10e6221c43c88b9109e206c67b8dff0fb6100c5f78beb1bf600142de85c30c7a0a1c2eb825f019a13a4966825b09ce4c549eb4029800e013c01f8057004a010c0168461000216542428873110e007c0778ea3259a097c74a80291d39015e012805700d6001c94f82b1001a01ec6fb406b800e015c01f8025000200b4a26896a80af001c01282b102ce007c008806b0116015c072803d041a53040d98421224a0c2c19b406b804a0ac4000800700d600f4a2683391c2a1cea035c00102e63792021c007004a0ac40b3804300d64a7c6f7407b8116001c01f8167003e004406b822280d7000474b4043804a010c00382b102ce112423a805d003e19341e48011172630ac035803d041a0842035c25d1c3d010e00380250562059c000840a805f11d410694c111b90096230802f008600942ca805900860004003806b010201ea035c01f000e4ff40354025808600bc230802500ca01ea012c025008600040038081a53e3a6a03dc0431be50096021802f08c200940358065803e1654240887317761d6c05f4025800e019400f802f008600940c78011007a0834a6081b3061101ae021802f1c9e33647194065808600bc0008ee319b23b22021c4610002001c03c806b00860192035c01f005e001c000807908c216540328039067a0b1c3ad966280cb001c03c8001003e01569fe8dd2805f04040178007003e4ff403c8461000200b4021d55f1d4500be003800100f23a5c00f80070d2a4ff40008079005a00e401781430eb65aecb188eac805f001c03c801f27fa00b4000958c805b00046e940098e061dac56140018002098400440018012000400f8011005a59847c3802d2b0e21cc0048001003e0044090402d805e007c0088001000e00b40b3900a805b00b400f8009007200042318054805b000400f80111e5e007c0168007047a002401c805d08c61f2ca0d959710e616ec5dd81f30eb60bc2017c01f0022000417f4009803e00b48ab8008801712dc2d44009803e0794000c00104c2001c01680090086080415e4001800201ec016801f00121744003824303e64be4017818f007e002c139832d167603a422180cb2691002e02182bc8003002430080008013010c004803908c64f2cac087db10e616ec24f800b04c25392005c7e127d6045c00f949b018d002600580650102000631e828b005a075c231801f0c9a4f2c035929510e621e40048001103620e445c825b2b2e123416580678dae019a040c00b00ca010c7a84065805e118c9e5887310f221c440d88b9222e0204145806b252a49bc032800900020554ac085bd0b8618f4066825f0bae096c24693d70e2a0b2c98a4081a79621c488b804308c60a44a1d80011281002e021802f000e00b401f800b010228fc99e8f5123b621c488b926f02aa097c7e34081808600b40eb8463003e19347278c0f27960a2c035929510e621e425384a1000222e40339596801700b400f9157005e4f2c438911710e6206c021809d003e004432682ab00f60a2c94a926f001200040aa815b068a56043c3874f0b86298c31e825f001501ee6f9804380f6010c01c801f005a001c11e802f031e4f2cac09661231621e42dd8117117254a47e889a303961a547c4837705d23e0203dc043013a3e540218039003e00bc9e5918b067a21cc438872d0e9e02cc88b831b03264bf2021d3cb10e2445c02185bb01025602021c02f279621c488b88731036007c016800727fa08f423195291fa2072c31e8291019a4bf412d84e302a6055419f81151bd900be021807b17b600ba03dc02f0072010c23187db2c3a00b4003823d003e00fc01780392b0216ec0fa81d108c61f6c24f918b022e4f2c43980430892017432683c908a601ec19e87550e9e16a4b0f9241072501ee0218449000e017423886f909ea007c229802d005e00e4ac0833d0b7654ac06a4043805e00e400f800702ce00b411e869500221a4c01f8463013a05347ca95970b7607d42ec8abf0abd00be017807b000e059c252804280f700b4017801f22ae001c349823d0a121a5407b8cf7295221cc43a884f10fa100c6ff8e050b7658d490a80d924a5010e0358f1e805f001c0178167005a007c8ab8dee805f020c003804300ba007c01693fd047a118c3499253029a03646fd845300f638c471591a7059a164c381887910ea16a44918a53117221f423884f510ce1144317802e80f7001c02e802d24a6021c07184710df201ea021c043003d021e00f802d22ae020c70281a11bf901ee0039253003e08f401f864d07921f2c62192e30236009c011911507b205dc16283972c29015600887fd1f0d00b602a802d006e097401dc01f00223d0a01bc19b003d00b602a802d006e097401d8254806f00b401b82c300d500de02a8f32805b0154016818f006e001c043807b0132107c2ca809e813300e400f93cb2b0221cc2dd8bbb0cae031a03dc055006e021c003809900f5021e006801f067a1d6c302407b803e01ce6148344806f00b402a807b006e01cc003803d289a021c1288644810f001c01e944d02c501ce01b802d00f6385402a818f000e16540438073083e)))) (q (q (ReplayFast.packedGroup 6 0xda00cc023006a002428484ab018a15cc25285090d2a0d1a004c18f028e023c0048019006a029c0aa81d70c9a01bc01c800c803302740c78147005200260c7809d028e023c0aa8035004600940b386950172010400480cf22d2168c066800109564a5a004c04102ce063c04e8147011e05543328025006a08f434a80b90046006402e92531f2a0a4402581bd058a549400480be8097059c34a8665009615f43b58703175254945a8404b82ce00fe34a80be8033114c0b38bbf047a00fc332847d18a23e5421088230032016c90a808501fe175432a80a108a201cc8ff40418046031201ac04b00ae0104027818f011e051c2528023012e4a34a5d8145022e046c03380e301de15cc01a93f280af013c0c7804b011e051c011805701c658040774057831e023c0a384a5004618c402c84e528e6055c426936300ad01661348058809f063c025808f028e008ca80811b009e4a3404b8117028a035c033c46f0c621ce4186404f8096540408d818f011e051c011804f04ca03a2027c4a50c621ce413f80590ae6337a025c18f00960ac40b38261020a051a025c04b00fa013a025c04b031e0274011807f0386032c0a3810b09ca4d8c318893f1099012e0c7809d0046059c02580cb028e042c2728573094a18c449f8cdf109a1cc436480fd0d2e010a025c1c302cd008e0448067199e063c044808f028e019c011846f00964d8c42694db016604cc979404b8096046a033c0d7031e0224047814708de18c40339363109a20d427180e102da04cc0878013012503860c78089011e051c237863100ce03569b1884d106a13ac0594067804600aa01cc039051611bc93487eb0fda1fc442788b9080e019c9264089800a0984006809d004600a4002407d84de0352011c09d004603848ca803d0112059c9df809700ee0584946823d086a108402e86f900f9038604e802327fa052a038d48b00e103661f0832e817300fc19a402185f202e200bc021002d028630080e080f7119418c40299f2a29040154023800a008c012c6010141008e0aa80050046129401c85090cca059c255802500ba494c06c8f950386101434a88531102588405f402582ce08f401f8f95084231440e18b3500b61a542ff83351702181c5c1402381da00140aa803f08de059c11e807b08e2017437c925301b23e540e18695066a008c2558001019a0a4431e924d0e0621544298b4f167e22e444082c10cde19c4433879316d9008e01f82f524a608f427a859d08a6310c01292e3108a45c4011802880f7059c11e803f1f2a10840e191eb241e4b8c62186cf00f5041693b810482af11bc318951526a505560a9800480cf1284033415384ce01520a8c147005e00120a7c0df0055026e131800c8067046c06b827f00a900beaa7814b007611bc9fe802f005600cc0a7813b0136457c0a99656829f00ccb2b8155016500be23793fd005e015a0a5c0d7008f09a402a402f808e00ba068c59701a100be01795a4828f007c00391f90009000600096b0828b000457b414380020ffa0a0c001294504a60008cd0824b00047d2412180024a3a08fc00117a1047600090e4823700047ad410d800239ca085c0011ce10426000901e820b000469241018002389207ec0011ce903e60008f7881ef000467d40ef800236da074c00120c5039600090b881c7000486f40dd8002407206bc0011ef50356000909281a7000486c40cf8002435a066c00121b5032e0008e6c8193000480d40c7800236ca062c0011eed03060008f7c817f00047bf40bd8002312a05dc00121c102d60008db88167000478740af80023f52051c0011f59027e0008d68813300046da4095800242ea046c001216d021e0008f68810700046d340818002397203dc001216901ce0008ce080db00046d8406b8002364a032c00117a90166000906080af00046c3405580023ce2028c0011c71013e0008e4880870004737403b80023a8201bc2ab14bd00be3eb829112c100b600091e51aa500ae0008d52805319640f94025988608f492981b70356046c88a82c5077e585200fc0011ee900360008f4a800f000479240059bf200060128039000a0004006801f002208740578001001a025400f4005800e001403c816717b60092000c00104c200960068050800b007c00680248003007c006801100023d540028601193a001a000c00d000a007c00880070002063c01480791ca607bc01e944d2982083484480dd1e8d00060068001003e0044003802b27fa37a2006c02f04c200dc003800d00f200b42ca802f08c2016201bc02f04c200b4003800d00f200bc2308064805b001c006807902ce2f6c017400d805a00ec003800d000a08040178039011e1184245402d800e00b401d8005001a107c01b802f031e007c046851a806f007c3488004801b00bc006800104c23b6a016c02f006e00bc130802c807700bc01bc2d5000900be00f800727fa00bc003802908c200142ca8037090a21e445c821f083e01b201bc0070aa200a2017c029000e01e40b38005089207bc710841f2b062912016c001000e059c75d4029803e000402a8006800b00140168029006e007c008800700f200bc1309323213500de0148005005a001c03c802f006e098400f80110312019201bc007005201e400f8073005900be0038167003e0044130900a805b001400f8011000e) (q (ReplayFast.packedGroup 6 0x15fc1ad802f141e1d3c071401b807601e40158035005a037c2bf8a06802f1a3c01d84fb2b12005c0bc805300ae03b403c802b003611d466b802107b600740a480df13ee281c0cf8a00803b00ec02b804e803700ec02b800f00f200ac01a802d01be15fc1e14017807613ec02b800f15aa457c088801b002e493c00e802c80af00ec0b483ef23e2000409b85a10389014e9fd816a803300642b680f68013002401d404f80f2039a026c03b00be05e4056400f8076003c000847902fa4822007c03b0fce2264083800e809700ec0a08030801f00ec605813d02fa140408a8479001e47a429785448083022c01d401da57a150a007c17102f60edc058400b807652340258003001e26f4005804b08f2343c9338040801f012c5988002801703b400584790096000c27a9509009605d423c862d149d002e2cf817508f2012c00191cb0ee613d4026800b2c0a022ca4683ef074e03cc9ca8d0f292e130cacf811b221e53843608cdb0c96114429984468017003c00591610099003e005804d291a567c0ba859f2c0a11e43589496801701340ba859f2c0a012c23c93990036003c00e806300c2017c00184c309ea336c362950907ba002c09892db1c464eea026c59f02ea429c001804ba6de0044098404783063372020c77f03060102022d157008a099402a402983d200a2022c0290eba046a020c3bf0161006666b80728007000c00c403b800600ea01ec56d018100de07a8094805f032407a80ba8053000c0088018804713ac9958590803300ec000c001003d002608e856d01c900060048023003201e4255800108462a4200cc0790052063c073814f0956000400c8697005d00a60038063006e01e464493990956000406b8029007a00aa014c07915aa322406b816f01da3044031939908ea045c09280290d2e168c07d80d909821af4103403d828a00f408d8029027e1a5c4b285a3161900f639c9556806f01e42558001006e108c01e80e7000e053c566403da7d2003c8ab8c89199e325408d8b3316be09941a080a2806f00042558079006e063c0a780e7005e1a4400c4037806e52240034037800e4fa40078475185601e4667811b16661a4c059842b018500c6080810b01ea0432011c009004600c40028079005601e401b814f024e162c23a806327621f94406954b034500de0118006806300d401b8031007304342b68080806f01e406d403180624ec43f193ad010d00d61678108805b032405d85f10119008e0a1802d07c600dc0b48135006a008a01bc079006e52349cc8045007202d404f80830c7a1a4c2758467107255dc04c4039a91a030405980870d2613ac55380f8806f01e401580c5018218f423580d4806b02a49cc829d003601c2016c11b04d60012011c04d03890026004801e8033008c2d58ad680130024098802d000e006400084ab0b16039c0a78ad7114200be2158acc805b4c8c0034019a7fa0012004c0090261002e0458302801300240948ccf00090026098800922ae001400f811b02564802004c05504ca046a001c0090022035c02382630032000c0a1800b01da00b403491950236007c39c800d005a1a34255842b0d1e1d8c0008b84805b53fc09740198016050c01995010055000e001868d0135000e0168019000601a40a1800b0052046c00f81250e720514aab4029a32a00a2016c019000601a40a1800b012e00a61fd80012c720c8200cc14327f600ca001c003005600dc0054003800600b401781430016059ca80801900ee00a421040198016050ca80811b003e051400c402988e6017437c823d2552024200cc7390032048c0144019ac7203c2001c02d0286023c0058019006a00dc0638065023e01b40418053000500de3468166806b002c0a1802d003210840178167012e0fec34785a312ca58e45c440198016050c0168035005e1a341318018806b11cc099816719ce2f0c01e805d087210ec37c82f5297e0a6c34785a32ae60c442fb95530cc21a0c4ab822c805f031c036809908da129427285c10c6e2192016c143005a002a00cc16700d5000e252800b031e1394126824124f201ec92b9233096a000c39c87370e5e04b4319885b091e2004434400b800e0024008800b04c6035a005c019005e002a019c26d023500be9fd80258066046a00cc00d003e0064005800901ae162c25281bb0d1a03e436488532276224401b400b8016001200cc01f1f3a00aa005c09d03860032004c0c1004a02740048019005e007a004c00904c20012004c00d0016009400480390c0210ac073814f1405008e2cb858b0199002e011800b0033006499180248017006400586010069002e00c809d1f2a00640128009013a070c0058695029a16ac06685972a19002e04e8019038603b411e80090d9e021c34a814d0082046c3ad8bbb0fda21fc0058019004a046423780bf01660a4412580a5093e0644068400b8eb6114c3e6914d0b76127c7e89683045201d429a80bd25ca002c24e404184d6006201cc019006b02747ca402382a6006600c80251f3a008a00cc0050032009401581bb006a00de08d882f016500d69fe803384da035a00cc0050032553c00f4019805600149fe8023004a006441780328033035c2c584a508de18c400c802984d2028a012c009000d008e04e8151003d006626292cc8013027400485090956129400c86650522) (ReplayFast.packedGroup 4 0x6c08680090236005c07e8101079605f40658585289e00bc3b585a916e9009e00481208027004c01d401d8052003e06b8033001300ec004800f249e04e4a6a400f801e0012004c03b00124fec0004009801200ea00dc0390075004e009801700f200ac0058c8902d2522406580fd008602048f888610219003e00d803b011e00260048169009600ec00481690006003c00b81dc801300ec001813d22be007423a80b7002e004c03c800907c62f5c075832d2a3e1a62004c00f002e16a46748008803b00ec001813d0ff5004e34680030076007405582bf2bf6009c0098169026e0b040df80b700f203ac19681f10d263224016810b04d20142016c03b003a02ac15f95fb004e004c0b48137058206fc05b807901d60cb40f894f4801300ec01a801700f200ac00785a9005a014c0049271006100be01d82c11725007600e8017001e16a4029868d0d26012a00cc019007500763468002802f005c3478002802f00ec02b84fb002e007434a802f0096115409d933d0092004c0bd81130a460732017c69500ae00749fd804a801300ec01b8008803b00ec4888005003700440a040178076014c02b800f00f2005c09e80e702361a3c00d847515aa040c026803b00f2039c003803b01da006c23a802119ae0f6c01d80790056037c5038a0113fe))) (q (ReplayFast.packedGroup 3 0x10ac007401380120044060803b018a004c278800900f200ac04386c3007d003e01d804108ea51d45228b9315aa0adc00a400981ae09bc000c00f0296003c002954f003e006c00e800901ae02cc01d93bf086a10ec00c80010042005c34780c5000e021c05f84650c6e008a00cc03b0dfe1bf400c82a10d05008601d93bf086a011c687802101da4b6c18882df2426493c00b401d8076006c9468117001201e4015801d006602bc9ad80dc803b553c08d826d01a5006e8ca8024800300ec0ac954f0001005e01e808680270024059400f808a0012004c03b003a009c009800f0022006c56a803b004e004c00e800f0022) (q (ReplayFast.packedGroup 1 0xac0048011001e002c00180010026039c003805501be1a4c614842b01f2053429f80be8027099c000400f80121a4c01d80090022000c009845300f2) (ReplayFast.packedGroup 0 0x1008a00141308002800300ec000813080070034000c03b00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35277 : (runProg 6 (evenMask 217) (s35277,get4 s35277 0) p35277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h34 h36 h38 h44 h72 h74 h85 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s35277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7426 u104 104),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R (R Z4740 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6070 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R (R Z6914 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3727,Z7654,(R Z190 u72 72)⟩,⟨(R u22 Z1114 22),(R (R Z4847 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6285,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2845,Z7027,Z2845,Z2845⟩⟩,⟨⟨Z645,(R (R Z3996 u8 8) u72 72),Z7850,Z645⟩,⟨(R u91 Z1384 91),Z5141,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6664,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7166,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z768,(R Z4384 u36 36),Z768,Z768⟩,⟨Z1532,(R Z5756 u36 36),Z1532,Z1532⟩,⟨Z2443,Z6794,Z2443,Z2443⟩,⟨Z3260,(R (R Z7278 u10 10) u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R Z7467 u104 104),(R u65 Z28 65)⟩,⟨Z1002,(R (R Z4759 u8 8) u72 72),Z1002,Z1002⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6102 u10 10) u74 74),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2687,Z6934,Z2687,Z2687⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3786,Z7680,(R (R Z322 u5 5) u8 8)⟩,⟨Z1184,(R (R Z4869 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6369 u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z680,(R (R Z4032 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1401 27),Z5282,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2356,Z6720,Z2356,Z2356⟩,⟨(R u121 Z3142 121),(R (R Z7191 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z796,Z4508,Z796,Z796⟩,⟨(R u27 Z1559 27),Z5801,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,Z6833,Z2477,Z2477⟩,⟨(R Z3289 u56 56),(R Z7299 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z7506,(R u65 Z67 65)⟩,⟨Z1029,(R (R Z4783 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1895 101),(R (R Z6190 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3839,Z7784,(R u27 Z518 27)⟩,⟨(R u120 Z1236 120),(R (R Z4901 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2219 u108 108),Z6475,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),Z7077,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,⟨(R u21 Z1455 21),Z5397,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,Z6745,Z2382,Z2382⟩,⟨Z3183,(R (R Z7212 u10 10) u74 74),Z3183,Z3183⟩⟩,⟨⟨(R Z825 u72 72),(R Z4556 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z5955,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2553 34),Z6872,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3309,Z7341,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z7541 u104 104),(R u65 Z126 65)⟩,⟨(R u22 (R u21 Z1098 21) 22),(R (R Z4819 u8 8) u72 72),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u37 Z1961 37),(R (R Z6224 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,Z7004,Z2796,Z2796⟩⟩,⟨⟨(R u44 Z585 44),Z3880,(R Z7810 u104 104),(R u44 Z585 44)⟩,⟨Z1346,Z5039,Z1346,Z1346⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6572 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2975 121),Z7113,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z742,Z4242,Z742,Z742⟩,⟨Z1507,(R Z5667 u36 36),Z1507,Z1507⟩,⟨Z2421,Z6765,Z2421,Z2421⟩,⟨Z3207,(R (R Z7244 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u22 Z901 22),Z4670,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1644,Z6022,Z1644,Z1644⟩,⟨Z2594,Z6895,Z2594,Z2594⟩,⟨Z3373,Z7388,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3470,Z7431,(R u1 Z10 1)⟩,⟨(R u91 Z970 91),(R (R Z4745 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6080,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2662,Z6918,Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3745,Z7658,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1154,(R (R Z4853 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6305,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2889 120),Z7031,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z654,(R (R Z4004 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1389 91),(R Z5154 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6670,Z2329,Z2329⟩,⟨Z3100,(R (R Z7176 u10 10) u74 74),Z3100,Z3100⟩⟩,⟨⟨Z773,Z4418,Z773,Z773⟩,⟨Z1539,(R Z5768 u36 36),Z1539,Z1539⟩,⟨(R u44 Z2447 44),Z6800,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3265,(R (R Z7282 u10 10) u74 74),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7479,(R u65 Z32 65)⟩,⟨Z1010,(R (R Z4765 u8 8) u72 72),Z1010,Z1010⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6138 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u120 Z2692 120),Z6941,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z346,Z3794,Z7701,Z346⟩,⟨(R Z1196 u85 85),(R (R Z4876 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6383,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z687,(R (R Z4044 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1421 91),Z5354,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2367,Z6726,Z2367,Z2367⟩,⟨(R u121 Z3150 121),(R (R Z7197 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4520,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),Z5851,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6851,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3294,Z7309,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7513,(R u1 Z90 1)⟩,⟨Z1035,(R (R Z4790 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u101 Z1899 101),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R Z6974 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3859,Z7788,(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4988,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2224 44),Z6479,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,Z7083,Z2946,Z2946⟩⟩,⟨⟨(R Z719 u74 74),Z4160,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1483,Z5417,Z1483,Z1483⟩,⟨Z2394,(R (R Z6749 u10 10) u74 74),Z2394,Z2394⟩,⟨Z3193,(R (R Z7229 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨(R Z829 u72 72),(R Z4572 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1621,Z5982,Z1621,Z1621⟩,⟨(R u34 Z2560 34),Z6877,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3319,Z7351,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7555,Z141⟩,⟨(R u22 (R u21 Z1102 21) 22),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u37 Z1971 37),(R (R Z6230 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2821,Z7008,Z2821,Z2821⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3884,(R Z7817 u104 104),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1356 u74 74),Z5081,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2284 37),Z6592,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),Z7119,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,Z4258,Z752,Z752⟩,⟨(R u22 Z1511 22),(R Z5710 u36 36),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2431,(R Z6771 u104 104),Z2431,Z2431⟩,⟨Z3211,(R (R (R Z7257 u10 10) u74 74) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z923,Z4704,Z923,Z923⟩,⟨Z1649,Z6031,Z1649,Z1649⟩,⟨Z2618,Z6899,Z2618,Z2618⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,Z7439,(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R (R Z4750 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6086,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2676,(R Z6924 u104 104),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3752,(R Z7663 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z6338,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2896 120),Z7035,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z668,(R (R (R Z4012 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨(R u91 Z1393 91),Z5175,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z6688,Z2342,Z2342⟩,⟨(R u57 Z3106 57),(R (R Z7182 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z778,Z4442,Z778,Z778⟩,⟨(R Z1548 u86 86),(R Z5776 u36 36),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2451,Z6820,Z2451,Z2451⟩,⟨Z3271,(R (R Z7286 u10 10) u74 74),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,Z7483,(R u1 Z36 1)⟩,⟨Z1016,(R (R Z4772 u8 8) u72 72),Z1016,Z1016⟩,⟨(R u37 Z1885 37),(R (R Z6174 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),Z6945,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u72 72),Z3816,Z7727,(R Z350 u72 72)⟩,⟨Z1201,(R (R Z4883 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6390,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2934 121),Z7056,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z696 u10 10),Z4080,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u91 Z1425 91),Z5370,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z6730,Z2371,Z2371⟩,⟨Z3172,(R (R Z7201 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z809,Z4532,Z809,Z809⟩,⟨(R u91 Z1584 91),Z5890,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),(R Z6857 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3301 120),Z7317,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7520,(R u1 Z100 1)⟩,⟨Z1040,(R (R Z4794 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1904 101),(R (R Z6213 u10 10) u74 74),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u22 Z2771 22),Z6979,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u91 Z555 91),Z3864,Z7794,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5018 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2230 44),Z6497,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),Z7089,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4188,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1498 u85 85),Z5569,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,(R (R Z6755 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3199,(R (R Z7234 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z866 65),Z4616,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,(R Z5997 u104 104),Z1628,Z1628⟩,⟨Z2580,Z6883,Z2580,Z2580⟩,⟨Z3327,(R Z7372 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3689,Z7560,(R (R Z167 u8 8) u36 36)⟩,⟨(R u22 Z1106 22),(R (R Z4837 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u101 Z1995 101),Z6248,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2830 u56 56),(R Z7013 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z618,(R (R Z3976 u8 8) u72 72),Z7836,Z618⟩,⟨(R u27 Z1368 27),Z5115,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2291 37),(R Z6613 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2998,Z7144,Z2998,Z2998⟩⟩,⟨⟨Z757,(R Z4276 u36 36),Z757,Z757⟩,⟨(R u22 Z1515 22),Z5735,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2435,Z6778,Z2435,Z2435⟩,⟨Z3236,(R (R Z7263 u10 10) u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z930 u86 86),Z4728,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1653,(R (R Z6036 u10 10) u74 74),Z1653,Z1653⟩,⟨Z2627,(R (R Z6903 u10 10) u74 74),Z2627,Z2627⟩,⟨Z3388,(R Z7403 u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7459,(R u65 Z24 65)⟩,⟨Z992,(R (R Z4755 u8 8) u72 72),Z992,Z992⟩,⟨Z1814,Z6094,Z1814,Z1814⟩,⟨Z2683,Z6929,Z2683,Z2683⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3763,Z7675,(R (R Z297 u72 72) u86 86)⟩,⟨Z1180,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2106 121),Z6355,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7039 u10 10) u74 74),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z673,(R (R Z4020 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1397 27),Z5199,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R (R Z6714 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7186 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z784,Z4468,Z784,Z784⟩,⟨(R Z1552 u86 86),Z5790,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2455,Z6825,Z2455,Z2455⟩,⟨Z3280,(R (R Z7291 u10 10) u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3577,Z7487,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1025,(R (R Z4777 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u101 Z1891 101),(R (R Z6185 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R Z6951 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,(R Z7773 u104 104),(R u65 Z447 65)⟩,⟨(R u22 Z1212 22),(R (R Z4888 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2209,(R Z6462 u104 104),Z2209,Z2209⟩,⟨(R u121 Z2938 121),Z7068,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,⟨(R u91 Z1429 91),(R Z5376 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2378,Z6734,Z2378,Z2378⟩,⟨Z3178,(R (R (R Z7207 u10 10) u74 74) u104 104),Z3178,Z3178⟩⟩,⟨⟨Z816,Z4546,Z816,Z816⟩,⟨(R u91 Z1591 91),Z5938,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R Z6861 u104 104),Z2537,Z2537⟩,⟨(R u120 Z3305 120),Z7337,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,Z7536,(R u65 Z116 65)⟩,⟨(R u22 (R u21 Z1051 21) 22),(R (R Z4813 u8 8) u72 72),(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6219 u10 10) u74 74),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2784,Z6988,Z2784,Z2784⟩⟩,⟨⟨Z565,Z3874,(R Z7805 u104 104),Z565⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨(R u44 Z2239 44),Z6524,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2955 57),Z7094,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z729,Z4212,Z729,Z729⟩,⟨(R u22 Z1502 22),(R Z5610 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2414,(R (R Z6760 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3203,(R (R Z7239 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z887,Z4662,Z887,Z887⟩,⟨Z1640,Z6009,Z1640,Z1640⟩,⟨(R Z2590 u98 98),Z6889,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3352,Z7384,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3694,Z7634,Z183⟩,⟨(R u22 Z1110 22),(R (R Z4842 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u101 Z1999 101),Z6269,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2837 120),Z7023,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3984 u8 8) u72 72),Z7840,(R Z639 u5 5)⟩,⟨(R u91 Z1380 91),Z5125,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R Z6622 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7161,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z761,Z4304,Z761,Z761⟩,⟨(R u22 Z1520 22),Z5751,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2439,Z6788,Z2439,Z2439⟩,⟨Z3251,(R (R (R Z7268 u10 10) u74 74) u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4734 u8 8) u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1657,Z6055,Z1657,Z1657⟩,⟨Z2641,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2641,Z2641⟩,⟨Z3443,Z7408,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7428,(R u1 Z5 1)⟩,⟨(R u27 Z954 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6077,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2649,(R (R Z6915 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨Z191,Z3729,Z7655,Z191⟩,⟨Z1148,(R (R Z4848 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6293,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2858,Z7028,Z2858,Z2858⟩⟩,⟨⟨Z647,(R (R Z3998 u8 8) u72 72),Z7851,Z647⟩,⟨(R u91 Z1385 91),Z5145,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6665,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),Z7172,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z770,Z4404,Z770,Z770⟩,⟨Z1533,(R Z5758 u36 36),Z1533,Z1533⟩,⟨Z2444,Z6795,Z2444,Z2444⟩,⟨Z3262,(R (R Z7279 u10 10) u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,Z7474,(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4760 u8 8) u72 72),Z1003,Z1003⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6114,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2688,Z6935,Z2688,Z2688⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3787,Z7682,(R (R Z323 u5 5) u8 8)⟩,⟨Z1193,(R (R Z4870 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u34 Z2122 34),(R Z6370 u104 104),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2915 57),(R (R Z7047 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z681,(R (R Z4038 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1402 27),Z5292,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2358,Z6722,Z2358,Z2358⟩,⟨(R u121 Z3143 121),(R (R Z7193 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4510,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z5805,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6835,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3290 u56 56),Z7301,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3613,Z7507,(R (R Z87 u74 74) u98 98)⟩,⟨Z1031,(R (R Z4787 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u101 Z1896 101),(R (R Z6197 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z6957,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3840,Z7785,(R u27 Z531 27)⟩,⟨(R u120 Z1245 120),(R (R Z4902 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2220 u108 108),Z6476,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z7079,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z713,Z4146,Z713,Z713⟩,⟨Z1470,Z5400,Z1470,Z1470⟩,⟨Z2388,Z6746,Z2388,Z2388⟩,⟨Z3184,(R (R Z7213 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z826,(R Z4560 u36 36),Z826,Z826⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u34 Z2555 34),Z6873,(R u34 Z2555 34),(R u34 Z2555 34)⟩,⟨(R u120 Z3310 120),Z7344,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z7543 u104 104),(R u65 Z127 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),(R (R Z4824 u8 8) u72 72),(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u37 Z1962 37),(R (R Z6225 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2804 u86 86),Z7005,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z596,Z3881,(R Z7811 u104 104),Z596⟩,⟨Z1351,Z5041,Z1351,Z1351⟩,⟨Z2276,Z6580,Z2276,Z2276⟩,⟨(R u121 Z2976 121),Z7114,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z744,Z4246,Z744,Z744⟩,⟨(R u22 Z1508 22),(R Z5670 u36 36),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2427,Z6767,Z2427,Z2427⟩,⟨Z3208,(R (R Z7245 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z911,Z4672,Z911,Z911⟩,⟨Z1646,Z6026,Z1646,Z1646⟩,⟨Z2600,Z6896,Z2600,Z2600⟩,⟨Z3375,Z7389,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,Z7432,(R u1 Z15 1)⟩,⟨(R u91 Z971 91),(R (R Z4746 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R (R Z2670 u36 36) u56 56),Z6920,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3746,Z7659,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1158,(R (R Z4856 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u57 Z2067 57),Z6308,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2890 120),Z7032,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z660,(R (R Z4006 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1390 91),(R Z5155 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2335,Z6678,Z2335,Z2335⟩,⟨(R Z3101 u108 108),(R (R Z7177 u10 10) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z774,Z4428,Z774,Z774⟩,⟨Z1542,(R Z5771 u36 36),Z1542,Z1542⟩,⟨(R u44 Z2448 44),Z6801,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3267,(R (R Z7283 u10 10) u74 74),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,Z7480,(R u65 Z33 65)⟩,⟨Z1011,(R (R Z4766 u8 8) u72 72),Z1011,Z1011⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6162,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2693,Z6942,Z2693,Z2693⟩⟩,⟨⟨(R Z347 u72 72),Z3799,Z7703,(R Z347 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4877 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6385,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7051 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z691,(R (R Z4046 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1422 91),Z5356,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2368,Z6727,Z2368,Z2368⟩,⟨Z3155,(R (R Z7198 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z804,Z4524,Z804,Z804⟩,⟨(R u27 Z1571 27),Z5852,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6852,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u120 Z3298 120),Z7311,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7516,(R u1 Z91 1)⟩,⟨Z1037,(R (R Z4791 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u101 Z1901 101),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z6976,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z548 91),Z3860,Z7789,(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4995,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2226 44),Z6482,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),Z7084,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4162,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1494 u85 85),(R Z5544 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2398,(R (R Z6750 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3194,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨Z1622,Z5985,Z1622,Z1622⟩,⟨Z2563,Z6878,Z2563,Z2563⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3666,Z7556,(R (R Z163 u8 8) u36 36)⟩,⟨(R u22 (R u21 Z1103 21) 22),(R (R Z4831 u8 8) u72 72),(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R u37 Z1972 37),Z6237,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,(R Z7010 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3890,Z7833,(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1357 u74 74),Z5108,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2285 37),Z6593,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),Z7126,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4264,Z753,Z753⟩,⟨Z1512,Z5719,Z1512,Z1512⟩,⟨Z2432,Z6773,Z2432,Z2432⟩,⟨Z3219,(R (R Z7259 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z924,Z4722,Z924,Z924⟩,⟨Z1650,(R (R Z6033 u10 10) u74 74),Z1650,Z1650⟩,⟨Z2621,Z6900,Z2621,Z2621⟩,⟨Z3382,Z7399,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,Z7440,(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4751 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z6087,Z1799,Z1799⟩,⟨(R u120 Z2678 120),Z6926,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3753,(R Z7664 u104 104),(R (R Z294 u72 72) u86 86)⟩,⟨Z1167,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1167,Z1167⟩,⟨(R u121 Z2096 121),Z6340,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2898 120),Z7036,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z669,(R (R Z4014 u8 8) u72 72),Z669,Z669⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨Z2345,Z6690,Z2345,Z2345⟩,⟨(R u57 Z3112 57),(R (R Z7183 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z780,Z4444,Z780,Z780⟩,⟨Z1549,(R Z5780 u36 36),Z1549,Z1549⟩,⟨(R u44 Z2452 44),(R Z6821 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3274,(R (R Z7287 u10 10) u74 74),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7484,(R u1 Z38 1)⟩,⟨Z1018,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1018,Z1018⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6175 u10 10) u74 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u37 Z2706 37),Z6947,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z352,Z3818,Z7730,Z352⟩,⟨(R u22 Z1202 22),(R (R Z4884 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2170,Z6393,Z2170,Z2170⟩,⟨(R u121 Z2935 121),Z7059,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z699,(R Z4084 u36 36),Z699,Z699⟩,⟨(R u91 Z1426 91),Z5372,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2375,(R (R Z6731 u10 10) u74 74),Z2375,Z2375⟩,⟨Z3173,(R (R Z7203 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z810,Z4536,Z810,Z810⟩,⟨(R u91 Z1585 91),Z5898,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),(R Z6858 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3302,Z7332,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7531 u104 104),(R u1 Z101 1)⟩,⟨Z1041,(R (R Z4796 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1939 101),(R (R Z6214 u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6980,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3866,Z7796,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5019 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2233 44),Z6509,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),Z7090,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4204,Z724,Z724⟩,⟨(R Z1499 u85 85),Z5587,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2406,Z2406⟩,⟨Z3200,(R (R Z7235 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z872 65),Z4644,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1629,(R Z5998 u104 104),Z1629,Z1629⟩,⟨Z2582,(R (R Z6884 u10 10) u74 74),Z2582,Z2582⟩,⟨Z3339,(R Z7373 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z176,Z3690,Z7564,Z176⟩,⟨(R u22 Z1107 22),(R (R Z4838 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u101 Z1996 101),Z6257,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2831 u56 56),(R Z7014 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z621,(R (R Z3978 u8 8) u72 72),Z7837,Z621⟩,⟨(R u27 Z1377 27),Z5116,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),(R Z6614 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7158,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z758,Z4286,Z758,Z758⟩,⟨(R u22 Z1517 22),Z5736,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u44 Z2436 44),Z6781,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3240,(R (R Z7264 u10 10) u74 74),Z3240,Z3240⟩⟩,⟨⟨(R Z931 u86 86),Z4730,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1654,Z6046,Z1654,Z1654⟩,⟨Z2630,(R (R Z6905 u10 10) u74 74),Z2630,Z2630⟩,⟨Z3390,Z7405,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R Z7463 u104 104),(R u65 Z25 65)⟩,⟨Z995,(R (R Z4756 u8 8) u72 72),Z995,Z995⟩,⟨Z1815,Z6095,Z1815,Z1815⟩,⟨(R u120 Z2684 120),Z6930,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R Z298 u86 86),Z3776,Z7676,(R Z298 u86 86)⟩,⟨Z1181,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1181,Z1181⟩,⟨(R u121 Z2109 121),Z6357,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R Z7041 u10 10) u74 74),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z674,(R (R Z4022 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1398 27),Z5201,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2353 u38 38),Z6715,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7187 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z787,Z4472,Z787,Z787⟩,⟨Z1553,Z5793,Z1553,Z1553⟩,⟨Z2464,Z6826,Z2464,Z2464⟩,⟨Z3283,Z7293,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3589,Z7488,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1026,(R (R Z4778 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1892 101),(R (R Z6186 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),Z6953,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3830,(R Z7774 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4889 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2211,Z6470,Z2211,Z2211⟩,⟨(R u121 Z2939 121),Z7070,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,⟨(R u91 Z1430 91),(R Z5377 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2379,Z6736,Z2379,Z2379⟩,⟨Z3180,(R (R Z7209 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z819,Z4548,Z819,Z819⟩,⟨(R u91 Z1592 91),Z5946,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,Z6869,Z2541,Z2541⟩,⟨Z3306,Z7338,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7537,(R u65 Z117 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4814 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1958,(R (R Z6221 u10 10) u74 74),Z1958,Z1958⟩,⟨(R u120 Z2790 120),Z6990,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u44 Z574 44),Z3875,(R Z7807 u104 104),(R u44 Z574 44)⟩,⟨(R Z1330 u10 10),Z5026,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2242 44),Z6525,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2956 57),Z7109,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z732,(R Z4216 u36 36),Z732,Z732⟩,⟨Z1504,(R Z5615 u36 36),Z1504,Z1504⟩,⟨Z2415,(R (R Z6761 u10 10) u74 74),Z2415,Z2415⟩,⟨Z3204,(R (R (R Z7240 u10 10) u74 74) u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z894 22),Z4664,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1641,Z6010,Z1641,Z1641⟩,⟨(R Z2591 u98 98),Z6890,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3353,Z7385,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z187,Z3696,Z7637,Z187⟩,⟨(R u22 Z1111 22),(R (R Z4843 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u101 Z2000 101),Z6270,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2839 120),Z7024,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3986 u8 8) u72 72),Z7842,(R Z640 u5 5)⟩,⟨(R u91 Z1381 91),Z5127,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R Z6624 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7162,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z764,Z4308,Z764,Z764⟩,⟨Z1527,Z5752,Z1527,Z1527⟩,⟨(R u44 Z2440 44),Z6790,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3257,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3257,Z3257⟩⟩,⟨⟨(R Z935 u86 86),(R (R Z4737 u8 8) u72 72),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1658,Z6058,Z1658,Z1658⟩,⟨Z2642,(R (R Z6911 u10 10) u74 74),Z2642,Z2642⟩,⟨Z3446,Z7409,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,Z7429,(R u1 Z6 1)⟩,⟨(R u91 Z964 91),(R (R Z4742 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6078,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2651,(R (R Z6916 u10 10) u74 74),Z2651,Z2651⟩⟩,⟨⟨(R Z192 u72 72),Z3742,Z7656,(R Z192 u72 72)⟩,⟨(R u21 Z1151 21),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6295,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2886 120),Z7029,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z648,(R (R Z4000 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1387 91),Z5147,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6666,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,(R (R Z7173 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z771,Z4412,Z771,Z771⟩,⟨Z1536,(R Z5759 u36 36),Z1536,Z1536⟩,⟨Z2445,Z6797,Z2445,Z2445⟩,⟨Z3263,(R (R Z7280 u10 10) u74 74),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,Z7476,(R u65 Z30 65)⟩,⟨Z1005,(R (R Z4761 u8 8) u72 72),Z1005,Z1005⟩,⟨(R (R Z1867 u98 98) u104 104),Z6124,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u120 Z2690 120),(R Z6938 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3789,Z7699,(R (R Z324 u5 5) u8 8)⟩,⟨Z1194,(R (R Z4873 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6377,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2923 57),(R (R Z7048 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z685,(R (R Z4040 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1403 27),Z5345,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,(R Z6723 u104 104),Z2365,Z2365⟩,⟨(R u121 Z3144 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4512,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1565 27),Z5820,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6837,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3291,Z7303,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7509,Z88⟩,⟨Z1032,(R (R Z4788 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1897 101),(R (R Z6198 u10 10) u74 74),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),Z6958,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,Z7786,(R u91 Z541 91)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4903 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2221 u108 108),Z6477,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),Z7080,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z717,Z4148,Z717,Z717⟩,⟨Z1476,Z5401,Z1476,Z1476⟩,⟨Z2389,Z6747,Z2389,Z2389⟩,⟨Z3187,(R (R Z7214 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨(R Z827 u72 72),(R Z4564 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1618,(R (R Z5962 u10 10) u74 74),Z1618,Z1618⟩,⟨(R u34 Z2557 34),Z6875,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3313,Z7347,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7552,(R u65 Z129 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),(R (R Z4826 u8 8) u72 72),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u37 Z1969 37),(R (R Z6226 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩⟩,⟨⟨Z608,Z3882,(R Z7815 u104 104),Z608⟩,⟨(R Z1354 u74 74),Z5060,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2278 37),Z6582,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),Z7115,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z747,Z4250,Z747,Z747⟩,⟨(R u22 Z1509 22),Z5674,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2429,Z6768,Z2429,Z2429⟩,⟨Z3209,(R (R Z7246 u10 10) u74 74),Z3209,Z3209⟩⟩,⟨⟨Z913,Z4688,Z913,Z913⟩,⟨Z1647,Z6029,Z1647,Z1647⟩,⟨Z2606,Z6897,Z2606,Z2606⟩,⟨Z3376,Z7391,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3472,Z7435,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z973 91),(R (R Z4748 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6084,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6921,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,(R Z7661 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1160 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2070 57),(R Z6317 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u120 Z2892 120),Z7033,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z665,(R (R Z4008 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1391 91),Z5158,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,Z6680,Z2336,Z2336⟩,⟨(R Z3102 u108 108),(R (R Z7179 u10 10) u74 74),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z776,(R Z4432 u36 36),Z776,Z776⟩,⟨Z1545,(R Z5773 u36 36),Z1545,Z1545⟩,⟨Z2449,Z6803,Z2449,Z2449⟩,⟨Z3268,(R (R Z7284 u10 10) u74 74),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7481,(R u65 Z34 65)⟩,⟨Z1013,(R (R Z4767 u8 8) u72 72),Z1013,Z1013⟩,⟨(R u37 Z1879 37),(R (R Z6170 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,Z6943,Z2697,Z2697⟩⟩,⟨⟨(R Z348 u72 72),Z3811,Z7719,(R Z348 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z4880 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6386,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7052 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4048 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1423 91),Z5366,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2369,Z6728,Z2369,Z2369⟩,⟨Z3158,(R (R Z7199 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨Z806,Z4526,Z806,Z806⟩,⟨(R u27 Z1572 27),Z5874,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2488,Z6853,Z2488,Z2488⟩,⟨(R u120 Z3299 120),(R Z7312 u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z7518,(R u1 Z92 1)⟩,⟨Z1038,(R (R Z4792 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u101 Z1902 101),(R (R Z6209 u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6977,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z550 91),Z3861,Z7790,(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5012 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2227 44),Z6483,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),Z7086,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z721,Z4178,Z721,Z721⟩,⟨(R Z1495 u85 85),(R Z5545 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,(R (R Z6752 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3196,(R (R Z7232 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4584 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1626,Z5986,Z1626,Z1626⟩,⟨Z2571,Z6881,Z2571,Z2571⟩,⟨Z3322,Z7365,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3668,Z7558,(R (R Z164 u8 8) u36 36)⟩,⟨(R u22 (R u21 Z1104 21) 22),(R (R Z4833 u8 8) u72 72),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨(R u37 Z1973 37),Z6238,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2827 u56 56),(R Z7011 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z616 u108 108),Z3891,Z7834,(R Z616 u108 108)⟩,⟨(R Z1358 u74 74),Z5112,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2287 37),(R Z6606 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),Z7139,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z754,Z4270,Z754,Z754⟩,⟨Z1513,Z5722,Z1513,Z1513⟩,⟨Z2433,Z6776,Z2433,Z2433⟩,⟨Z3233,(R (R Z7261 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z925,Z4724,Z925,Z925⟩,⟨Z1651,(R (R Z6034 u10 10) u74 74),Z1651,Z1651⟩,⟨Z2623,(R (R Z6901 u10 10) u74 74),Z2623,Z2623⟩,⟨Z3384,Z7400,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,Z7441,(R u65 Z22 65)⟩,⟨Z985,(R (R Z4752 u8 8) u72 72),Z985,Z985⟩,⟨Z1812,Z6090,Z1812,Z1812⟩,⟨(R u120 Z2679 120),Z6927,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3754,Z7673,(R Z295 u72 72)⟩,⟨Z1168,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R u121 Z2100 121),Z6341,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2900 120),(R (R Z7037 u10 10) u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z670,(R (R Z4016 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1395 27),Z5177,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z6697,Z2348,Z2348⟩,⟨(R u57 Z3117 57),(R (R Z7184 u10 10) u74 74),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z781,Z4448,Z781,Z781⟩,⟨(R Z1550 u86 86),(R Z5787 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u44 Z2453 44),Z6823,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3276,(R (R Z7288 u10 10) u74 74),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3574,Z7485,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1019,(R (R Z4775 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u101 Z1889 101),(R (R Z6178 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),Z6948,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z429 u10 10),Z3820,(R Z7770 u104 104),(R Z429 u10 10)⟩,⟨(R u22 Z1203 22),(R (R Z4886 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u44 Z2175 44),Z6396,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2936 121),Z7065,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z700,Z4088,Z700,Z700⟩,⟨(R u91 Z1427 91),(R Z5373 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2376,Z6732,Z2376,Z2376⟩,⟨Z3174,(R (R Z7204 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z813,Z4542,Z813,Z813⟩,⟨(R u91 Z1586 91),Z5918,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2525 121),(R Z6859 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,Z7334,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7533,(R u1 Z104 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),(R (R Z4797 u8 8) u72 72),(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1940 101),(R (R Z6217 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2780 120),Z6983,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3868,(R Z7803 u104 104),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5021,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2235 44),Z6513,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2953 57),Z7092,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z726,Z4206,Z726,Z726⟩,⟨Z1500,(R Z5588 u36 36),Z1500,Z1500⟩,⟨Z2407,(R (R Z6758 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3201,(R (R Z7236 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨(R Z878 u85 85),Z4648,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1634,(R Z5999 u104 104),Z1634,Z1634⟩,⟨Z2585,Z6886,Z2585,Z2585⟩,⟨Z3341,(R Z7374 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z181,Z3691,Z7565,Z181⟩,⟨(R u22 Z1108 22),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u101 Z1997 101),(R Z6261 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2833 120),(R Z7015 u104 104),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z622,(R (R Z3980 u8 8) u72 72),Z7838,Z622⟩,⟨(R u91 Z1378 91),(R Z5117 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R Z6618 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7159,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨(R u22 Z1518 22),Z5737,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2437,Z6782,Z2437,Z2437⟩,⟨Z3245,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R Z932 u86 86),Z4732,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1655,Z6047,Z1655,Z1655⟩,⟨Z2632,(R (R Z6906 u10 10) u74 74),Z2632,Z2632⟩,⟨Z3403,Z7406,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7465 u104 104),(R u65 Z26 65)⟩,⟨Z999,(R (R Z4757 u8 8) u72 72),Z999,Z999⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R u120 Z2685 120),Z6931,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z300,Z3780,Z7678,Z300⟩,⟨Z1182,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1182,Z1182⟩,⟨Z2112,Z6358,Z2112,Z2112⟩,⟨(R u120 (R Z2909 u104 104) 120),(R (R Z7042 u10 10) u74 74),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨Z675,(R (R Z4024 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1399 27),Z5235,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2354 u38 38),Z6716,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7188 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z789,(R Z4476 u36 36),Z789,Z789⟩,⟨(R u27 Z1554 27),Z5796,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2465,Z6827,Z2465,Z2465⟩,⟨(R Z3285 u56 56),Z7295,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7503,(R u65 Z62 65)⟩,⟨Z1027,(R (R Z4781 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1893 101),(R (R Z6187 u10 10) u74 74),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6954,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z455 u74 74),Z3833,Z7782,(R Z455 u74 74)⟩,⟨Z1232,(R (R Z4891 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2214,Z6472,Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z7071,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,Z4140,Z707,Z707⟩,⟨Z1446,(R Z5379 u36 36),Z1446,Z1446⟩,⟨Z2380,Z6737,Z2380,Z2380⟩,⟨Z3181,(R (R Z7210 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z822,Z4550,Z822,Z822⟩,⟨(R u91 Z1596 91),Z5953,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2544 34),Z6870,(R u34 Z2544 34),(R u34 Z2544 34)⟩,⟨(R u120 Z3307 120),Z7339,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,Z7538,(R u65 Z118 65)⟩,⟨(R u22 (R u21 Z1096 21) 22),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u37 Z1959 37),(R (R Z6222 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2791 120),(R Z7001 u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z582,Z3876,(R Z7808 u104 104),Z582⟩,⟨(R Z1331 u10 10),Z5029,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6569 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2973 121),(R Z7110 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z733,Z4220,Z733,Z733⟩,⟨(R u22 Z1505 22),Z5619,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2418,(R (R Z6762 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3205,(R (R Z7242 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u22 Z896 22),Z4666,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1642,Z6018,Z1642,Z1642⟩,⟨(R Z2592 u98 98),Z6892,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3359,Z7386,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3699,Z7640,(R Z188 u72 72)⟩,⟨(R u22 Z1112 22),(R (R Z4844 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z2009 u104 104),Z6276,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2840 120),Z7025,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3988 u8 8) u72 72),Z7846,(R Z642 u5 5)⟩,⟨(R u91 Z1382 91),(R Z5128 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),(R Z6625 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7163,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z765,Z4378,Z765,Z765⟩,⟨Z1529,(R Z5754 u36 36),Z1529,Z1529⟩,⟨(R u44 Z2441 44),Z6791,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3258,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z936,(R (R Z4738 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6066,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2644,(R (R Z6912 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3451,Z7410,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,Z7430,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),(R (R Z4744 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6079,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2656,Z6917,Z2656,Z2656⟩⟩,⟨⟨(R Z193 u72 72),Z3743,Z7657,(R Z193 u72 72)⟩,⟨(R u21 Z1152 21),(R (R Z4852 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6303,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u120 Z2887 120),Z7030,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z650,(R (R Z4002 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1388 91),(R Z5152 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6669,Z2325,Z2325⟩,⟨(R Z3099 u108 108),(R (R Z7174 u10 10) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z772,Z4416,Z772,Z772⟩,⟨Z1538,(R Z5763 u36 36),Z1538,Z1538⟩,⟨(R u44 Z2446 44),(R Z6798 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3264,(R (R Z7281 u10 10) u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7478,(R u65 Z31 65)⟩,⟨Z1008,(R (R Z4762 u8 8) u72 72),Z1008,Z1008⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6137 u104 104),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 Z2691 120),Z6940,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z343,Z3792,Z7700,Z343⟩,⟨(R Z1195 u85 85),(R (R Z4874 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6381,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u57 Z2929 57),(R (R Z7049 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z686,(R (R Z4042 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1404 27),Z5346,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2366,Z6725,Z2366,Z2366⟩,⟨(R u121 Z3149 121),(R (R Z7196 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4516 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),Z5850,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2485 u104 104),(R Z6848 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u120 Z3292 120),Z7304,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,Z7510,(R u1 Z89 1)⟩,⟨Z1034,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1034,Z1034⟩,⟨(R u101 Z1898 101),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6973,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,Z7787,(R u91 Z544 91)⟩,⟨Z1254,(R Z4911 u36 36),Z1254,Z1254⟩,⟨Z2222,Z6478,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z7081,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4154,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1477,Z5415,Z1477,Z1477⟩,⟨Z2392,(R (R Z6748 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3192,(R (R Z7227 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨(R Z828 u72 72),(R Z4568 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1620,Z5973,Z1620,Z1620⟩,⟨(R u34 Z2558 34),Z6876,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z7554,(R u65 Z130 65)⟩,⟨(R u22 (R u21 Z1101 21) 22),(R (R Z4827 u8 8) u72 72),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u37 Z1970 37),(R (R Z6228 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2817,Z7007,Z2817,Z2817⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3883,(R Z7816 u104 104),(R (R Z613 u74 74) u108 108)⟩,⟨Z1355,(R Z5078 u36 36),Z1355,Z1355⟩,⟨(R u37 Z2281 37),Z6590,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),Z7116,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z751,Z4252,Z751,Z751⟩,⟨Z1510,Z5677,Z1510,Z1510⟩,⟨Z2430,Z6770,Z2430,Z2430⟩,⟨Z3210,(R (R Z7247 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z918,Z4700,Z918,Z918⟩,⟨Z1648,Z6030,Z1648,Z1648⟩,⟨Z2616,Z6898,Z2616,Z2616⟩,⟨Z3378,Z7394,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,Z7438,(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z4749 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6085,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u120 Z2674 120),Z6923,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z247,Z3750,(R Z7662 u104 104),Z247⟩,⟨(R u21 Z1162 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2086 u33 33),Z6333,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u120 Z2894 120),Z7034,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z666,(R (R (R Z4010 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨(R u91 Z1392 91),Z5172,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z6681,Z2341,Z2341⟩,⟨(R Z3103 u108 108),(R (R (R Z7180 u10 10) u74 74) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z777,Z4436,Z777,Z777⟩,⟨(R Z1547 u86 86),(R Z5774 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2450,Z6804,Z2450,Z2450⟩,⟨Z3270,(R (R Z7285 u10 10) u74 74),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3568,Z7482,Z35⟩,⟨Z1014,(R (R Z4768 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u37 Z1880 37),(R (R Z6173 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,Z6944,Z2700,Z2700⟩⟩,⟨⟨(R Z349 u72 72),Z3813,Z7721,(R Z349 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4882 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6388,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2933 121),Z7054,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4052,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1424 91),Z5367,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2370,Z6729,Z2370,Z2370⟩,⟨Z3166,(R (R Z7200 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨Z807,Z4528,Z807,Z807⟩,⟨(R u91 Z1580 91),(R (R Z5886 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2490 57),Z6854,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,Z7315,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,Z7519,(R u1 Z99 1)⟩,⟨Z1039,(R (R Z4793 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u101 Z1903 101),(R (R Z6210 u10 10) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z6978,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z554 91),Z3862,Z7792,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5014 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2229 44),Z6486,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),(R Z7087 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4182,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1496,Z5556,Z1496,Z1496⟩,⟨Z2403,(R (R Z6753 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3198,(R (R Z7233 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z859 65),Z4592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1627,Z5994,Z1627,Z1627⟩,⟨Z2574,Z6882,Z2574,Z2574⟩,⟨Z3326,Z7367,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3670,Z7559,(R (R Z166 u8 8) u36 36)⟩,⟨(R u22 (R u21 Z1105 21) 22),(R (R Z4836 u8 8) u72 72),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨(R u37 Z1974 37),Z6247,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2829 u56 56),(R Z7012 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z3974 u8 8) u72 72),Z7835,(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1362 27),Z5113,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2290 37),(R Z6609 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),Z7140,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u22 Z1514 22),Z5732,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2434,Z6777,Z2434,Z2434⟩,⟨Z3234,(R (R Z7262 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z929,Z4726,Z929,Z929⟩,⟨Z1652,(R (R Z6035 u10 10) u74 74),Z1652,Z1652⟩,⟨Z2626,(R (R Z6902 u10 10) u74 74),Z2626,Z2626⟩,⟨Z3385,Z7402,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,Z7442,(R u65 Z23 65)⟩,⟨Z989,(R (R Z4754 u8 8) u72 72),Z989,Z989⟩,⟨Z1813,Z6092,Z1813,Z1813⟩,⟨(R u120 Z2680 120),Z6928,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3756,Z7674,(R (R Z296 u72 72) u86 86)⟩,⟨Z1173,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1173,Z1173⟩,⟨(R u121 Z2102 121),Z6354,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2903 120),(R (R Z7038 u10 10) u74 74),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z671,(R (R Z4018 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1396 27),Z5191,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),Z6713,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7185 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z783,Z4464,Z783,Z783⟩,⟨(R Z1551 u86 86),Z5789,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u44 Z2454 44),Z6824,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3277,(R (R Z7290 u10 10) u74 74),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7486,(R u1 Z41 1)⟩,⟨Z1021,(R (R Z4776 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1890 101),(R (R Z6180 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6950,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3823,(R Z7771 u104 104),(R u65 Z443 65)⟩,⟨Z1206,(R (R Z4887 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2207,Z6398,Z2207,Z2207⟩,⟨(R u121 Z2937 121),Z7067,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z701,Z4114,Z701,Z701⟩,⟨(R u91 Z1428 91),(R Z5375 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2377,Z6733,Z2377,Z2377⟩,⟨Z3175,(R (R Z7206 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨Z815,Z4544,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5922 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),(R Z6860 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3304 120),(R Z7335 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z7534,(R u65 Z115 65)⟩,⟨(R u22 (R u21 Z1046 21) 22),(R (R Z4798 u8 8) u72 72),(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨(R u101 Z1941 101),(R (R Z6218 u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2781 120),Z6986,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z560,Z3873,(R Z7804 u104 104),Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5022,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2236 44),Z6517,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2954 57),Z7093,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z728,Z4210,Z728,Z728⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨Z2412,(R (R Z6759 u10 10) u74 74),Z2412,Z2412⟩,⟨Z3202,(R (R Z7237 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z883,Z4652,Z883,Z883⟩,⟨Z1635,Z6005,Z1635,Z1635⟩,⟨(R Z2588 u98 98),Z6887,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3351,(R Z7376 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3692,Z7566,Z182⟩,⟨(R u22 Z1109 22),(R (R Z4840 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u101 Z1998 101),(R Z6262 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2834 120),Z7022,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z634,(R (R Z3982 u8 8) u72 72),Z7839,Z634⟩,⟨(R u91 Z1379 91),Z5120,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z6621 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7160,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨Z1519,Z5750,Z1519,Z1519⟩,⟨Z2438,Z6787,Z2438,Z2438⟩,⟨Z3247,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z933,(R (R Z4733 u8 8) u72 72),Z933,Z933⟩,⟨Z1656,Z6054,Z1656,Z1656⟩,⟨Z2639,(R (R Z6908 u10 10) u74 74),Z2639,Z2639⟩,⟨Z3441,Z7407,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R Z7466 u104 104),(R u65 Z27 65)⟩,⟨Z1001,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1001,Z1001⟩,⟨Z1854,(R (R Z6101 u10 10) u74 74),Z1854,Z1854⟩,⟨(R u120 Z2686 120),Z6932,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3784,Z7679,(R (R Z321 u5 5) u8 8)⟩,⟨Z1183,(R (R Z4868 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2117,Z6366,Z2117,Z2117⟩,⟨(R u120 (R Z2910 u104 104) 120),(R (R Z7044 u10 10) u74 74),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z679,(R (R Z4028 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1400 27),(R Z5274 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),Z6719,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7190 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z793,Z4506,Z793,Z793⟩,⟨(R u27 Z1558 27),Z5799,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2471,Z6830,Z2471,Z2471⟩,⟨(R Z3288 u56 56),Z7296,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R Z7504 u104 104),(R u65 Z64 65)⟩,⟨Z1028,(R (R Z4782 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u101 Z1894 101),(R (R Z6188 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6955,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z512,Z3835,Z7783,Z512⟩,⟨(R u120 Z1234 120),(R (R Z4895 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z2217 u108 108),Z6474,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),Z7076,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z711,Z4142,Z711,Z711⟩,⟨Z1447,Z5387,Z1447,Z1447⟩,⟨Z2381,Z6744,Z2381,Z2381⟩,⟨Z3182,(R (R Z7211 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨(R Z824 u72 72),Z4552,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),Z5954,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2547 34),Z6871,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨(R u120 Z3308 120),Z7340,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R Z7540 u104 104),(R u65 Z125 65)⟩,⟨(R u22 (R u21 Z1097 21) 22),(R (R Z4817 u8 8) u72 72),(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u37 Z1960 37),(R (R Z6223 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2793 120),Z7003,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u44 Z583 44),Z3879,(R Z7809 u104 104),(R u44 Z583 44)⟩,⟨Z1344,Z5033,Z1344,Z1344⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6570 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),Z7112,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z739,Z4226,Z739,Z739⟩,⟨Z1506,(R Z5663 u36 36),Z1506,Z1506⟩,⟨Z2420,(R (R Z6763 u10 10) u74 74),Z2420,Z2420⟩,⟨Z3206,(R (R Z7243 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z898,Z4668,Z898,Z898⟩,⟨Z1643,Z6021,Z1643,Z1643⟩,⟨(R Z2593 u98 98),(R Z6893 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3372,Z7387,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3726,(R Z7652 u104 104),(R Z189 u72 72)⟩,⟨(R u22 Z1113 22),(R (R Z4846 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6282,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2841 120),Z7026,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3994 u8 8) u72 72),Z7848,(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),Z5136,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),(R Z6626 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7165,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z766,Z4380,Z766,Z766⟩,⟨Z1530,(R Z5755 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2442 44),Z6792,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3259,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u27 Z941 27),(R (R Z4739 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6068,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2645,(R (R Z6913 u10 10) u74 74),Z2645,Z2645⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35277 ok35277)
