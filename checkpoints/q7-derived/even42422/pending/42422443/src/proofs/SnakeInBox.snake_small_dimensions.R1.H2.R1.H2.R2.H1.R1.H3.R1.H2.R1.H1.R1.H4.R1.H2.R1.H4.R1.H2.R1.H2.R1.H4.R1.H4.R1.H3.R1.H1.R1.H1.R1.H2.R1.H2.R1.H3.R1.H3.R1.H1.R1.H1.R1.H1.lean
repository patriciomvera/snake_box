import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s43124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 130854501072956) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1144006673658003496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115490054320) (lf 1134992876326420508) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911075) (lf 6051198663690790535176) (lf 16040911075) (lf 16040911075))) (node (node (lf 7305658333200028598407) (lf 3293521) (lf 8707755023276515573828) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 1008913531397734458) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058124478226382986) (lf 9371972909123995729972) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110620845065368920025317422) (lf 5682263784414951669772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1144031962425442390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416773) (lf 1112492471449255948) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 8781316789903305113614) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 711654512359882780) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 1008905282241953844) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 14898937907) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023808609) (lf 882802293920530452) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1138823) (lf 3326251) (lf 13959692368) (lf 1138823)) (node (lf 11745435815) (lf 136352529055788) (lf 11745435815) (lf 11745435815)) (node (lf 125908377247941) (lf 1008893185466564638) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882600) (lf 114358336749576) (lf 16644882600) (lf 16644882600))) (node (node (lf 1171595) (lf 3211615) (lf 1062963869859545168) (lf 1171595)) (node (lf 131403519221903) (lf 1008911878976176192) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 70926084202577) (lf 107761535320076) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117110136283269) (lf 105562781081664) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466535) (lf 125357412712548) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 891811142040076302) (lf 15101255893) (lf 15101255893)) (node (lf 8389615707) (lf 6936714440123032567822) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329101) (lf 1008892087766876188) (lf 1946329101) (lf 1946329101)) (node (lf 95509714816837451367415836) (lf 125353990160484) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265145767599913156766) (lf 882803944261713956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 116061638501487749844697152) (lf 1062930884510711828) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1409392645) (lf 3244349) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 97318121824421) (lf 95666840666158) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865442498) (lf 1135009369000722476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846282987) (lf 1071953477465128968) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105864873598982) (lf 3195245) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 864788446912512144) (lf 117660831105096) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 62128917192777) (lf 1135030259722092640) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 936845488912203788) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 13087408240) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 138551552344176) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 10335182874) (lf 1794139) (lf 1794139)) (node (lf 8389615725) (lf 8191291195521168441358) (lf 8389615725) (lf 8389615725))) (node (node (lf 52228882915343) (lf 810734803673841694) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135011022429913244) (lf 711654507863588892) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15772475619) (lf 1112519962998456388) (lf 15772475619) (lf 15772475619)) (node (lf 3227913) (lf 8707745992987516633114) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 1071965574777389126) (lf 7231862348606289805445)) (node (lf 6789194545579406164104) (lf 1008913530995081268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 8265006131814288850990) (lf 876635) (lf 876635)) (node (lf 139104127590605) (lf 8707800026287440527368) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559497) (lf 3424627) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337380) (lf 1035944471856726100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 882803942382665736) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 8191291194421656813580) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254890043) (lf 86871082860574) (lf 8254890043) (lf 8254890043)) (node (lf 8389353557) (lf 12616958003) (lf 8389353557) (lf 8389353557)) (node (lf 70927023726687) (lf 11812372500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999903581552427150) (lf 864783496760524840) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325179) (lf 6862999529118679597084) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 6936606350433440595976) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 129753378816036) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 122058944790596) (lf 155655)) (node (lf 125906229436549) (lf 105562444922924) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 1116978477548830748) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 84671522357256) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 8781587035567761784900) (lf 9740205143286557491204)) (node (lf 3154436111) (lf 1116994971498381370) (lf 3154436111) (lf 3154436111)) (node (lf 15906480325) (lf 1144016568389795898) (lf 15906480325) (lf 15906480325)) (node (lf 140203773485287) (lf 7231790286609372577804) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 29139004497941) (lf 85771571781660) (lf 29139004497941) (lf 29139004497941)) (node (lf 974905) (lf 1035951068926492768) (lf 974905) (lf 974905)) (node (lf 1098995421161226388) (lf 891811141905858572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023655) (lf 8191048001141289992206) (lf 2023655) (lf 2023655))) (node (node (lf 8043492070650799079562) (lf 783712106397941788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064438813) (lf 1008911879311720512) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023611969) (lf 7305757411287486660628) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1204363) (lf 3391797) (lf 130857722298476) (lf 1204363)) (node (lf 15503515811) (lf 139651063988268) (lf 15503515811) (lf 15503515811)) (node (lf 954875284410613892) (lf 8265006128515753967656) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742819) (lf 9127854088) (lf 7315742819) (lf 7315742819))) (node (node (lf 147337511018500) (lf 3514795) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176731410598) (lf 1035933476740448320) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966989007) (lf 1135030259721961544) (lf 14966989007) (lf 14966989007)) (node (lf 958515) (lf 129751768203276) (lf 958515) (lf 958515))) (node (node (lf 7822230218758660702340) (lf 116557897359444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023615) (lf 1135032463510175844) (lf 2023615) (lf 2023615)) (node (lf 15101255833) (lf 12013699092) (lf 15101255833) (lf 15101255833)) (node (lf 17114833147) (lf 936845489046421518) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186389) (lf 1035913685531148316) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472891) (lf 139647641436272) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 1112503468176310308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3219847) (lf 107762474844186) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 7674737337554715590692) (lf 4630683653)) (node (lf 11879653543) (lf 1135002772938129454) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1135012667535654956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 8781496930589865377800) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 483379) (lf 126456924258376) (lf 483379) (lf 483379)) (node (lf 1513271053890756686) (lf 1135043453861691504) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859795) (lf 8781496932788888633356) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 138551552508028) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 1135043458626453624) (lf 12416622761) (lf 12416622761)) (node (lf 745499) (lf 96767358427162) (lf 745499) (lf 745499)) (node (lf 8389566573) (lf 8707863079980758712334) (lf 8389566573) (lf 8389566573))) (node (node (lf 10551960982613777399830) (lf 1008893187278503966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 6862945485923151052828) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 1062958375723958342) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244301) (lf 8781541976481743814682) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 1062971569662165086) (lf 2617319431)) (node (lf 1342104577880981538) (lf 98965375549492) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794253) (lf 9371954891426951331886) (lf 1794253) (lf 1794253)) (node (lf 138554371817676) (lf 8781650052977196253192) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 936845489248256140) (lf 3228021) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916265447573) (lf 1117009268907638868) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 806222408020246540) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 999876091680899084) (lf 16712114405) (lf 16712114405))) (node (node (lf 828746454143238280) (lf 954870333587488792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528627387) (lf 98965710602284) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510256157) (lf 13153894451) (lf 6510256157) (lf 6510256157)) (node (lf 140204578824383) (lf 114359142055956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 811043) (lf 954855489308098600) (lf 811043) (lf 811043)) (node (lf 9371810785588751483038) (lf 7084387479601361141788) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443547813) (lf 8190984947447971807240) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 13154779204) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548883) (lf 3408169) (lf 114362497499206) (lf 548883)) (node (lf 8412526037914533249156) (lf 116561319460908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 9372062967922403770396) (lf 1728707) (lf 1728707)) (node (lf 16711999717) (lf 7674539163777948139528) (lf 16711999717) (lf 16711999717))) (node (node (lf 92919001391241) (lf 3539287) (lf 8707800060372300988486) (lf 92919001391241)) (node (lf 7449468943) (lf 1144016569262653498) (lf 7449468943) (lf 7449468943)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 84671790792716) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83417800140907063963435012) (lf 92368641548328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 974887) (lf 1117015862219309152) (lf 974887) (lf 974887)) (node (lf 12618104419007622332438) (lf 1071933684510515212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259515448) (lf 107761669537806) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 837755301926486044) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 116557896908872) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 15973376110) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889525345) (lf 8781532965983954173972) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597587) (lf 3424567) (lf 936845490522816548) (lf 1597587)) (node (lf 8486285992611741450374) (lf 107214061240366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 837768490630152236) (lf 1630279) (lf 1630279)) (node (lf 8255299691) (lf 8191093033839028895752) (lf 8255299691) (lf 8255299691))) (node (node (lf 7526974222789667537028) (lf 3539301) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783081) (lf 1116998270033264704) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040714439) (lf 136347495825480) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 6936714439023520940044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910035) (lf 123154967126112) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361316282518) (lf 126456924340326) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852185) (lf 891794094777851924) (lf 16711852185) (lf 16711852185)) (node (lf 17114816747) (lf 7231970431693979353102) (lf 17114816747) (lf 17114816747))) (node (node (lf 86321998758028) (lf 1116999920441557020) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115557138589) (lf 8264843990133075312664) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 122057602613299) (lf 70925010329681) (lf 70925010329681)) (node (lf 3318163) (lf 129752707727386) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 936838891037130788) (lf 11074084997)) (node (lf 11879653541) (lf 864790093830291508) (lf 11879653541) (lf 11879653541)) (node (lf 44535120437257) (lf 139646433034284) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 8707745983091911983112) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316511015053) (lf 3285391) (lf 97316511015053) (lf 97316511015053)) (node (lf 1532083) (lf 136352529055816) (lf 1532083) (lf 1532083)) (node (lf 1008921229322190992) (lf 2023475) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007157) (lf 8191237151226128269324) (lf 2007157) (lf 2007157))) (node (node (lf 1261021641035644936) (lf 878287699444989976) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526425) (lf 1144052856904466556) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 11006271524) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 1062927585975828494) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606218076303) (lf 1135014319085289502) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 864776894657429532) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 1112519963803762768) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162383) (lf 8781650062872800903194) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3244363) (lf 7305793462074738245692) (lf 10134560903)) (node (lf 1342130966965370914) (lf 1135014320561684532) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794255) (lf 8265006135112823734324) (lf 1794255) (lf 1794255)) (node (lf 62129856929895) (lf 5682236762817187397644) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1144030866671910996) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 12013633548) (lf 5704933445) (lf 5704933445)) (node (lf 16980549845) (lf 81373390077966) (lf 16980549845) (lf 16980549845))) (node (node (lf 32437673615379) (lf 1035911486507892760) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004373065261234) (lf 116557896908844) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1567305452923551772) (lf 13288128563) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 1148555360443547838) (lf 9933160468) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 1351717) (lf 1351717)) (node (lf 1441222253865320504) (lf 864776895194464284) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9003074083391570215076) (lf 78074452492296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522841) (lf 15839133804) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 13288603718) (lf 1138821)) (node (lf 3154452519) (lf 125357412614188) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910847266882) (lf 8486285987109820284958) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16644882660) (lf 11812274184) (lf 16644882660) (lf 16644882660))) (node (node (lf 756688309476966532) (lf 3277149) (lf 8781650087062056714310) (lf 756688309476966532)) (node (lf 97318524477583) (lf 954868683447631936) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 1135012667536048192) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712428351662) (lf 693631317019148300) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 99516339626131) (lf 13087408172) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515687) (lf 1144037459983581280) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 9530433550) (lf 14967038151) (lf 14967038151)) (node (lf 16712114361) (lf 129751902421006) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025421) (lf 85771235688476) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 139647641436232) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 1466496) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926621089857) (lf 8707800032884510294036) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 872488965) (lf 3359035) (lf 7305757420083579682852) (lf 872488965)) (node (lf 1333096278779019300) (lf 1008913530592428078) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98530627489893313900199942) (lf 1135006070465789996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 891809492369981448) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 864788446912512144) (lf 1144019867797536832) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16040714383) (lf 1144050653250650184) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 8191093036038052151308) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 126453502009446) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1144040762276560998) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253227672) (lf 1112503467102568468) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 7674737325460087685134) (lf 16846119099) (lf 16846119099))) (node (node (lf 103364630315148) (lf 1144021518205829148) (lf 103364630315148) (lf 103364630315148)) (node (lf 864795044787683484) (lf 8265006119719660945432) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6913040483) (lf 936856486645727300) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 999895884635029530) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 999906881227702340) (lf 13221601413)) (node (lf 101716705222793) (lf 954862086377865268) (lf 101716705222793) (lf 101716705222793)) (node (lf 745551) (lf 1144037459110920236) (lf 745551) (lf 745551)) (node (lf 13429788193594314407980) (lf 8707754990291166740488) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 114910844559503) (lf 3457393) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538930286613) (lf 963886877818667092) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159329734800) (lf 9127223304) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121131061) (lf 8191246158425383026700) (lf 8121131061) (lf 8121131061))) (node (node (lf 1261038683667202056) (lf 783709907374686232) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16711622809) (lf 85771571232796) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331868826) (lf 1441843) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000063164) (lf 7305604288900155785236) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 855771350710796430) (lf 783718703467708456) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1026906483658686492) (lf 12953575583) (lf 12953575583)) (node (lf 15369789637) (lf 5460866824533992112136) (lf 15369789637) (lf 15369789637)) (node (lf 3293455) (lf 107763145932836) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 8781541995173441486908) (lf 11208351879)) (node (lf 4094009357) (lf 878307492936286266) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 1144013269854912564) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 7305550241306580729868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 117657073221718) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308434414017740820) (lf 738667312688955404) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443416757) (lf 7305577264003856629774) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404224882845128286226) (lf 1134990678310223896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1548349) (lf 138548129792044) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 13959299123) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 7305649324896429572116) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 55528894308389) (lf 1116985075893731368) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305118384) (lf 954848888547246108) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 7231763262812585050120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277083) (lf 108864268189756) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 12617515068) (lf 155653)) (node (lf 88255274414894044026257412) (lf 1144021519011135528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 1144000075715379228) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 7674512142180183867400) (lf 15504007367) (lf 15504007367))) (node (node (lf 1122313) (lf 3342673) (lf 8781541999571487998020) (lf 1122313)) (node (lf 59926403915789) (lf 1026922978950807610) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432133) (lf 8265006138411358617658) (lf 14027432133) (lf 14027432133)) (node (lf 110621361578709332567638062) (lf 81373255860236) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1220629) (lf 3309953) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1144031966183538774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 882803942651101196) (lf 14295802005) (lf 14295802005)) (node (lf 974935) (lf 666610818766503950) (lf 974935) (lf 974935))) (node (node (lf 102815008776339) (lf 756690508633669660) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 1008908580776837178) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 14899634270) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808577) (lf 936845489449074708) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1204359) (lf 3359023) (lf 129757271130206) (lf 1204359)) (node (lf 11342766215) (lf 138547794247724) (lf 11342766215) (lf 11342766215)) (node (lf 125907840311429) (lf 9371954882630858309662) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644866216) (lf 122054918258696) (lf 16644866216) (lf 16644866216))) (node (node (lf 1269899) (lf 3277151) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 1008913531800387648) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989263) (lf 1144030862041055304) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186193) (lf 108861046964236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6641530511650192507012) (lf 107215269789760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466519) (lf 1117018061242564708) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 936847138313863182) (lf 16711868629) (lf 16711868629)) (node (lf 8389615675) (lf 7231862345302922264590) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878293) (lf 1008913529384468508) (lf 4093878293) (lf 4093878293)) (node (lf 95509714830349899516968988) (lf 1144039659342381156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161194654) (lf 1112496871106445348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162371) (lf 90170288537626) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3277117) (lf 8191237164420267802660) (lf 2483134469)) (node (lf 92919941079177) (lf 107214061568046) (lf 92919941079177) (lf 92919941079177)) (node (lf 963883583311200390) (lf 105557948629036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1126030764565946594) (lf 96766151098376) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 105564995911824) (lf 123154631229512) (lf 105564995911824) (lf 105564995911824)) (node (lf 12396716473473078771784) (lf 1144037459111051360) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2056419) (lf 999895883695505420) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 136349106659448) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 139647305891952) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 12013748250) (lf 778331) (lf 778331)) (node (lf 8658067565) (lf 8707800029585975410702) (lf 8658067565) (lf 8658067565))) (node (node (lf 52228882882575) (lf 864777999202385950) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671898681500) (lf 711654510547943452) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15504007331) (lf 936857586157355078) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 7674737332057157451802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3227975) (lf 108863463358534) (lf 1105927)) (node (lf 3959808045) (lf 1026919680415924276) (lf 3959808045) (lf 3959808045)) (node (lf 1486246157188972610) (lf 1035923578652524590) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1135037413930598604) (lf 8781587002582412951560) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 792713258540826760) (lf 3473779) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593337364) (lf 116557561593940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 1112497968739041288) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 8707800028486463782924) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876937) (lf 83572212432920) (lf 10268876937) (lf 10268876937)) (node (lf 8254906427) (lf 1008893187614048286) (lf 8254906427) (lf 8254906427)) (node (lf 6107602973) (lf 12617932860) (lf 6107602973) (lf 6107602973)) (node (lf 115457138711704186634747966) (lf 103364025614356) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1335331) (lf 878307491728326696) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 7084360458003596869660) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 7231754255613330292744) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 130852890460196) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 129755526299716) (lf 286727)) (node (lf 810740302977712260) (lf 107215269134380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 811075) (lf 1134992876326748188) (lf 811075) (lf 811075)) (node (lf 15503777959) (lf 6051225685288554807304) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152082650513412) (lf 3424599) (lf 936856483223175236) (lf 9740205152082650513412)) (node (lf 7449468967) (lf 1116999922454822970) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 1008908578629353530) (lf 13758931085) (lf 13758931085)) (node (lf 140203773485231) (lf 7305577262904345001996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190542357) (lf 107212853870620) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 123154631360608) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 891789700019830796) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 90169483231246) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539944263818) (lf 878297595318222876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860077) (lf 105562780860480) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424664186958) (lf 15838666860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889590897) (lf 8191201126827155750932) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335435) (lf 3473717) (lf 15838740588) (lf 1335435)) (node (lf 11745419399) (lf 810743599766863918) (lf 11745419399) (lf 11745419399)) (node (lf 1026932878448541828) (lf 1144006672785145896) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8255283307) (lf 6936714436824497684488) (lf 8255283307) (lf 8255283307))) (node (node (lf 147337511141389) (lf 3375461) (lf 147337511141389) (lf 147337511141389)) (node (lf 1071953480082833550) (lf 1035935129564659776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040730831) (lf 1144037459110920264) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 130851279847436) (lf 974947) (lf 974947))) (node (node (lf 7822230220957683957892) (lf 116561319952468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1368215) (lf 1144039659006836836) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 9933086740) (lf 16711868569) (lf 16711868569)) (node (lf 16980599019) (lf 999895883829723150) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 85771236016156) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665309) (lf 1144050654458658936) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 135802975027270) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 108861986488346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 8191246171619522560036) (lf 4630814725)) (node (lf 11342766217) (lf 1135014320159031342) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453701) (lf 1144019866924613676) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478821) (lf 7305793433487435923464) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7600842271574581174410) (lf 3162479) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 417827) (lf 9329049672) (lf 417827) (lf 417827)) (node (lf 1513271053890756680) (lf 1144050653250650224) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1859763) (lf 846753704350023692) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 139647641542782) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1144050654123114616) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 96767358984218) (lf 6376087579) (lf 6376087579)) (node (lf 8389566525) (lf 8781650056275731136526) (lf 8389566525) (lf 8389566525))) (node (node (lf 87421577519247) (lf 1008913529518686238) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 756690504137375772) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520101) (lf 1071965574978715718) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260685) (lf 8191291202118238208026) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764803079) (lf 3490121) (lf 1071978768916922462) (lf 4764803079)) (node (lf 1342130966160048162) (lf 107214464221236) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925325) (lf 7084387492795500675124) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598604) (lf 999873892657643528) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936845489248256136) (lf 3252619) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702859493557) (lf 1135023663659057236) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 1112467182681440268) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 8781713105571002810380) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 963853892469833752) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 102264245534764) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402653) (lf 13154803780) (lf 8389402653) (lf 8389402653)) (node (lf 140203773386943) (lf 122055723565076) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 954870334661230632) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 837755300114546716) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 8707493781512778776584) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 13288996934) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548899) (lf 3424553) (lf 122059079008326) (lf 548899)) (node (lf 1026919682161262724) (lf 123154631229484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1859779) (lf 9372080982320913285148) (lf 1859779) (lf 1859779)) (node (lf 15504023721) (lf 8191047997842755108872) (lf 15504023721) (lf 15504023721))) (node (node (lf 6198790635083801870468) (lf 3178845) (lf 8781587036667273412678) (lf 6198790635083801870468)) (node (lf 61026049777679) (lf 1144021520219095098) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465223) (lf 9298167925027583557696) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696983726) (lf 6936669403027247153164) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980732527781374738436) (lf 107213659177000) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123072213014) (lf 1117015865977405536) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104422856248573974) (lf 1071933685114978316) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693419988264583224) (lf 108861181181966) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 15944730714125) (lf 878304192388087836) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 123154966773832) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862875) (lf 15972884590) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889525313) (lf 7674737328758622568468) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1597603) (lf 3473719) (lf 999895885306118180) (lf 1597603)) (node (lf 1384489) (lf 954858787842981934) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 864790088797028396) (lf 47834058006599) (lf 47834058006599)) (node (lf 909419) (lf 8707601867903835865096) (lf 909419) (lf 909419))) (node (node (lf 918813498284261508) (lf 3359079) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524493969) (lf 1116999922857476160) (lf 97318524493969) (lf 97318524493969)) (node (lf 13893165199) (lf 138546787516488) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 123158389719136) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 1117019160754192486) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 891811142442729492) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 7305793436785970806798) (lf 17114816731) (lf 17114816731))) (node (node (lf 103364630364308) (lf 1134992877333479452) (lf 103364630364308) (lf 103364630364308)) (node (lf 139101174472885) (lf 8412417942723020161048) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838161) (lf 122057602818142) (lf 8657838161) (lf 8657838161)) (node (lf 3326211) (lf 130852219371546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 1062939680603734052) (lf 13221568645)) (node (lf 101716168319113) (lf 878307492533633076) (lf 101716168319113) (lf 101716168319113)) (node (lf 1477220814650114056) (lf 116555749425196) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68726792429613) (lf 8781532959386884407304) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114908697059469) (lf 3309935) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466531) (lf 138551552344136) (lf 1466531) (lf 1466531)) (node (lf 114912791199888) (lf 1466487) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389599349) (lf 8707745985290935238668) (lf 8389599349) (lf 8389599349))) (node (node (lf 1261038683667218452) (lf 756688309610414104) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16711688377) (lf 83572547747864) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 12013830180) (lf 14967070875) (lf 14967070875)) (node (lf 139105000128748) (lf 84672327663636) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 122608365592731) (lf 1144001176099864606) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 85766739165212) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426180) (lf 114361222824016) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211535) (lf 1062934183045595162) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 8707746011679214305340) (lf 11208302727)) (node (lf 4094009381) (lf 1144013270727770164) (lf 4094009381) (lf 4094009381)) (node (lf 1925327) (lf 8412580087702768582708) (lf 1925327) (lf 1925327)) (node (lf 62129856929839) (lf 78074720927756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1008923973604081750) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 9396215820) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 6051198666989325418510) (lf 16980549813) (lf 16980549813))) (node (node (lf 50029859659795) (lf 83572212760600) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 123154966773804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567320846489042972) (lf 13289021510) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1148553160883421374) (lf 792723704303091732) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 55528088969251) (lf 1026927928699289640) (lf 55528088969251) (lf 55528088969251)) (node (lf 1441222253865304120) (lf 7822284264148849655836) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1892455) (lf 6051171642093026263048) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 15973351534) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 122059750096976) (lf 1204357)) (node (lf 6912548903) (lf 9329049644) (lf 6912548903) (lf 6912548903)) (node (lf 11953868501719538221060) (lf 783713204097630238) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136354878750888) (lf 103363220307976) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 756688309946753158) (lf 3293533) (lf 999907977518104646) (lf 756688309946753158)) (node (lf 131403519221927) (lf 954870336271843392) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989319) (lf 1144019866925006912) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 90169349013516) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 98965711314996) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 1144037463741677664) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 16577052686) (lf 14967038103) (lf 14967038103)) (node (lf 2039993) (lf 130851414065166) (lf 2039993) (lf 2039993))) (node (node (lf 1946378253) (lf 954848892238331932) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810909) (lf 123154966904928) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 1048695) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926620958785) (lf 8781587009179482718228) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 8707709969688055742500) (lf 1409359877)) (node (lf 1333088032240467976) (lf 1026916381881040942) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 98531217785703672605851654) (lf 1144013269854748716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 936845488643768328) (lf 15906726115) (lf 15906726115))) (node (node (lf 1216014782356905990) (lf 3506535) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105564995961000) (lf 1144021520621748288) (lf 105564995961000) (lf 105564995961000)) (node (lf 1712209) (lf 1144052852273938504) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 8707601870102859120652) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 126456924602470) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 136348770959472) (lf 8120639541) (lf 8120639541)) (node (lf 136353804877976) (lf 1071938082557026324) (lf 136353804877976) (lf 136353804877976)) (node (lf 9372081034554964132026) (lf 8191246159524894654478) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 756691608145297438) (lf 1302559) (lf 1302559)) (node (lf 1135012671898730676) (lf 1143997876692123672) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 7181492323) (lf 1112503470323793988) (lf 7181492323) (lf 7181492323)) (node (lf 3383707) (lf 1071953478673088538) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1062957276011003972) (lf 11074183301)) (node (lf 12416589993) (lf 954870335466537012) (lf 12416589993) (lf 12416589993)) (node (lf 876623) (lf 1135043453861691436) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 8781541966586139164680) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661720085) (lf 1008922877850550356) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 12013600776) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 8707754992490189996044) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122774184073) (lf 810731505138958360) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405299277976) (lf 1008892088102420508) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510305365) (lf 1466544) (lf 6510305365) (lf 6510305365)) (node (lf 1139548161054703804) (lf 7674539170375017906196) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999886538786652302) (lf 810740301231980584) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 85769423519772) (lf 17114341567) (lf 17114341567)) (node (lf 15369789605) (lf 5682227753418909384712) (lf 15369789605) (lf 15369789605)) (node (lf 3326223) (lf 108862657576996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 1062952874743267388) (lf 13355835527)) (node (lf 7315365933) (lf 107214866546746) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 9298167918430513791028) (lf 1925339) (lf 1925339)) (node (lf 61030076833839) (lf 7674485122781442850828) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 117660831318102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916741) (lf 96766418903052) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040562678857908) (lf 7674512145478718750734) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404368998033204142098) (lf 1135014318682636312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026805) (lf 139647641436204) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690034775) (lf 13960110160) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023841377) (lf 7674584206371291693076) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894341157) (lf 1116999921246863400) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 1008892084880998428) (lf 106115624304824) (lf 106115624304824)) (node (lf 13208400242012121219110) (lf 7674485120582419595272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293467) (lf 114361826410556) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 108864805060676) (lf 286725)) (node (lf 125906229436579) (lf 107214463729708) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 8412724189696705167388) (lf 565315) (lf 565315)) (node (lf 15504007335) (lf 8707529810309797806088) (lf 15504007335) (lf 15504007335))) (node (node (lf 40134926082057) (lf 3391829) (lf 891820486949388356) (lf 40134926082057)) (node (lf 59927477723149) (lf 102263910432826) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 9298023806540972556346) (lf 15906513101) (lf 15906513101)) (node (lf 110621361578709332299202606) (lf 6051198665889813790732) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46730922074131) (lf 83572548526104) (lf 46730922074131) (lf 46730922074131)) (node (lf 466995) (lf 1026943869671735392) (lf 466995) (lf 466995)) (node (lf 16443416725) (lf 1112496869495832588) (lf 16443416725) (lf 16443416725)) (node (lf 2040055) (lf 84671925010446) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 85771235459100) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 1026922979286351930) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 14899142750) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023743073) (lf 999895884232376340) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335431) (lf 3440943) (lf 130856782774366) (lf 1335431)) (node (lf 15503532199) (lf 138551552344108) (lf 15503532199) (lf 15503532199)) (node (lf 125908377182341) (lf 92363808931880) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 129751499767816) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 1026926277485690944) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731087) (lf 1144031961552699464) (lf 7449731087) (lf 7449731087)) (node (lf 1657395039200723052) (lf 114358605185036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7822122132367603810436) (lf 9664815176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564839) (lf 1117018065000661092) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 1112518859862933518) (lf 14430150809) (lf 14430150809)) (node (lf 8523833403) (lf 882802293517877262) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878285) (lf 1026906486276390940) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 136349106503792) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161129118) (lf 891811143516471332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3187075) (lf 11812421658) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3309885) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 11342766245) (lf 1116988374428614702) (lf 11342766245) (lf 11342766245)) (node (lf 1035941177349128326) (lf 1008911876090232876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 7231970428395444469768) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 3260781) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 123158389325896) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076936) (lf 9298276029010826690656) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056403) (lf 1062946278478807052) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 136352529252472) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 139651063988336) (lf 8120639513) (lf 8120639513)) (node (lf 745555) (lf 10335739930) (lf 745555) (lf 745555)) (node (lf 70926889492541) (lf 8781587005880947834894) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52231030431759) (lf 963857191004717086) (lf 52231030431759) (lf 52231030431759)) (node (lf 1564735) (lf 9297870667660967264284) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 1112503470458011718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178765) (lf 8191246166121964421146) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 999913478297469008) (lf 1006706695)) (node (lf 7181033517) (lf 1026927929504596020) (lf 7181033517) (lf 7181033517)) (node (lf 1695949) (lf 95665028399150) (lf 1695949) (lf 1695949)) (node (lf 138554371817700) (lf 936823497874341896) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936828446616682632) (lf 3506547) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568007182266614972436) (lf 116561319690324) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586579) (lf 936847137911209992) (lf 6107586579) (lf 6107586579)) (node (lf 112434676557187076642734132) (lf 936825696897597452) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416393365) (lf 107212584845336) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 92368640770088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353501) (lf 12617441340) (lf 8389353501) (lf 8389353501)) (node (lf 115457138711704186634616894) (lf 107762072190996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 92368305455144) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 810733699665920028) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 11006902308) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 130855037943876) (lf 548871)) (node (lf 1026919682362613922) (lf 9328721964) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1614019) (lf 1144000075715706908) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 7231817306008113594376) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205152083657170950) (lf 3473751) (lf 8781713136357328388164) (lf 9740205152083657170950)) (node (lf 4228243471) (lf 1135009370007896122) (lf 4228243471) (lf 4228243471)) (node (lf 15906480269) (lf 1008911876090298432) (lf 15906480269) (lf 15906480269)) (node (lf 140203773452463) (lf 7674512144379207122956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 86871083409438) (lf 46732801155093) (lf 46732801155093)) (node (lf 417831) (lf 123152819290179) (lf 417831) (lf 417831)) (node (lf 12618104422856248672326) (lf 936847138179645452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 11812323342) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 810733704162213916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 1116998270368809024) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 16577822828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889590881) (lf 7674728321559367811092) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597579) (lf 3359031) (lf 15972958318) (lf 1597579)) (node (lf 15503581351) (lf 864786795295408174) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 1008898683024703528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893035) (lf 7231862342004387381256) (lf 893035) (lf 893035))) (node (node (lf 1206988891270258692) (lf 3391845) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1071961176731410574) (lf 105562445316160) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448463) (lf 1144039658134208584) (lf 14027448463) (lf 14027448463)) (node (lf 811091) (lf 9396289548) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 117657408987222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023591) (lf 1144039662764933220) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 16577101844) (lf 16711950549) (lf 16711950549)) (node (lf 16980599003) (lf 1062946278613024782) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 107212853608476) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 702645107706527768) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338129) (lf 114361223217232) (lf 6510338129) (lf 6510338129)) (node (lf 3252619) (lf 114359544709146) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8191291207615796346916) (lf 9463472261)) (node (lf 101716705222821) (lf 1144009972192886830) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 7516782636) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 7674728314962298044424) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7600842271574514024582) (lf 3211631) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 13087146056) (lf 417811) (lf 417811)) (node (lf 123709085556881) (lf 1144052852273938544) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 7305793435686459179020) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 139651064135806) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1144050657881211000) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 999897533902471194) (lf 8255135771) (lf 8255135771)) (node (lf 8389500989) (lf 999877191192526862) (lf 8389500989) (lf 8389500989))) (node (node (lf 122606218076311) (lf 86870747643934) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341807) (lf 810733698323677212) (lf 4228341807) (lf 4228341807)) (node (lf 64328745918533) (lf 1112519963132674118) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 8707800036183045177370) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 1071986465498316908) (lf 4764852231)) (node (lf 1342130966965370924) (lf 1116991672963498036) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679499) (lf 8264979113515059462196) (lf 1679499) (lf 1679499)) (node (lf 138554371768524) (lf 8781713103371979554824) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 936845489248239752) (lf 3375481) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 1135023667417153620) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 806225706555179020) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114357) (lf 1062926486464200716) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 1008889888743620632) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 105562780467244) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389304349) (lf 13154312260) (lf 8389304349) (lf 8389304349)) (node (lf 1148555360443678942) (lf 129752305074196) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15235063971) (lf 963862688562855976) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047702584) (lf 9297996768450533867548) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 134706081079493) (lf 8781280757807751200776) (lf 134706081079493) (lf 134706081079493)) (node (lf 3473689) (lf 13960085584) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 129755660517446) (lf 9518817198302440767492)) (node (lf 1026919682362613892) (lf 123158389325868) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 837756396002181150) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 8707556831907562078216) (lf 16711999657) (lf 16711999657))) (node (node (lf 684626317392527492) (lf 3195229) (lf 936857582734803014) (lf 684626317392527492)) (node (lf 61027123585039) (lf 105562444988480) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 1076488969238724782) (lf 7231817308207136849932) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840616371454885892) (lf 9664815148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 1135030260728823904) (lf 1515699) (lf 1515699)) (node (lf 14967038163) (lf 9529876494) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623416) (lf 114358739402766) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 33537051025429) (lf 864776899690758172) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 9664593992) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862871) (lf 16577839214) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889394241) (lf 8781541973183208931348) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 1062946280089419812) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 954870335063883822) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 1008905279020367916) (lf 56630687899719) (lf 56630687899719)) (node (lf 876643) (lf 8781388844198808289288) (lf 876643) (lf 876643))) (node (node (lf 918820095555379338) (lf 3408231) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 106114751783057) (lf 1135012668542779456) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040845519) (lf 139646433361992) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 7305649320498383061004) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 125353990381668) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 1135033563021803622) (lf 4362543157) (lf 4362543157)) (node (lf 136354475983060) (lf 936847138716516372) (lf 136354475983060) (lf 136354475983060)) (node (lf 17114816699) (lf 7674728318260832927758) (lf 17114816699) (lf 17114816699))) (node (node (lf 103364630364300) (lf 1135014318951071772) (lf 103364630364300) (lf 103364630364300)) (node (lf 139101174472861) (lf 83567715909656) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321425) (lf 1112496872717058108) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 10335813658) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 891820490170613828) (lf 10000375941)) (node (lf 12416524453) (lf 98965375221812) (lf 12416524453) (lf 12416524453)) (node (lf 1477224663142154248) (lf 123152819290156) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13429788193594314408036) (lf 7674737322161552801800) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 97316511015049) (lf 3375473) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466515) (lf 139647305891912) (lf 1466515) (lf 1466515)) (node (lf 1008921229322190992) (lf 135805658841139) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121131109) (lf 8781532961585907662860) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428896601853558792) (lf 83572212203544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 711654512695427100) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 11006828580) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703804) (lf 6936669407425293664276) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218043535) (lf 1144021518340046878) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 954848888547016732) (lf 12953575611) (lf 12953575611)) (node (lf 13134604257418382426148) (lf 1071978769118249054) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244303) (lf 11812503588) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 8781532987974186729532) (lf 13355786375)) (node (lf 3020201997) (lf 1144021519816441908) (lf 3020201997) (lf 3020201997)) (node (lf 1695883) (lf 9298023803242437673012) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 6051171644292049518604) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 1008923977362178134) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852433477) (lf 16577036300) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 792714907807285262) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 107212585173016) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 9664593964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1567320846086340636) (lf 13288529990) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 9408965512754617893054) (lf 6936714443421567451156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 29140078370853) (lf 92368305782824) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 8412580074508629049372) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365639) (lf 792711608869699592) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195163) (lf 1441920) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 129756331606096) (lf 1335429)) (node (lf 6912598055) (lf 13087146028) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 9371729702649489375262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15436906664) (lf 107761266884616) (lf 15436906664) (lf 15436906664))) (node (node (lf 756688309946753156) (lf 3342685) (lf 8707863116264642429008) (lf 756688309946753156)) (node (lf 105015240155279) (lf 963875882702389312) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202605) (lf 11812306956) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525670533) (lf 107214464483380) (lf 117108525670533) (lf 117108525670533)) (node (lf 2023609) (lf 1035953267949748324) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 738668407637180430) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 9530507278) (lf 2056315) (lf 2056315))) (node (node (lf 4093878299) (lf 954870333855924252) (lf 4093878299) (lf 4093878299)) (node (lf 68723570745373) (lf 1135030261064368224) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 2023552) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926084087873) (lf 936830094944108564) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 8781496945983028166692) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 1026927929101942830) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821732469624815622) (lf 864793387331960876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 999895883427069960) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014783430647814) (lf 3539303) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 97318457376912) (lf 116557561364552) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750412361) (lf 9371972933313251541088) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 8781388846397831544844) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 9664815216) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 136352529055856) (lf 4362543145) (lf 4362543145)) (node (lf 136354475983000) (lf 1071955127537877012) (lf 136354475983000) (lf 136354475983000)) (node (lf 2072701) (lf 8707754993589701623822) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 86870747086878) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401697948) (lf 1008889886931681304) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023779) (lf 1062957276212330564) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 7674728324857902694426) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 936857585956028486) (lf 13221666949)) (node (lf 11879653513) (lf 963869285632622644) (lf 11879653513) (lf 11879653513)) (node (lf 745539) (lf 1144050653250650156) (lf 745539) (lf 745539)) (node (lf 13429788193594314358828) (lf 891787501600555016) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114908697043081) (lf 3359091) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 1026937272601968724) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 16577003528) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 8781541968785162420236) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 878300893584719896) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 85771571560476) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 1441911) (lf 8389402715) (lf 8389402715)) (node (lf 139104597409980) (lf 8781343814799604269076) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 999903581552459926) (lf 878300894658461736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 1116978477548273692) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 76974940848136) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391763) (lf 114360215797796) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 7315234829) (lf 963872584167505978) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 9371954894725486215220) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 8190993956846249820172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1117010364661170262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 98418102992908) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 8191020979543525720078) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501156891) (lf 1143997877564981272) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026797) (lf 837768496401563700) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701915) (lf 13959618640) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023841345) (lf 8707601874500905631764) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88253503491431971867082756) (lf 1134999474403246120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304816) (lf 85769423749148) (lf 106115624304816) (lf 106115624304816)) (node (lf 13208400238163494748198) (lf 8707502788712033533960) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3326235) (lf 122058407919676) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 114362363281476) (lf 548869)) (node (lf 125906229469349) (lf 107214866432044) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9150593952646429409308) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8781316786604770230280) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061028098481635332) (lf 3359063) (lf 8707800059272789360708) (lf 9740061028098481635332)) (node (lf 1433647) (lf 107214866874426) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 1135009369000837178) (lf 14027432077) (lf 14027432077)) (node (lf 110621361574202983892762670) (lf 6936642381429482881036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801122323) (lf 107212585435160) (lf 46732801122323) (lf 46732801122323)) (node (lf 466967) (lf 1026943873429831776) (lf 466967) (lf 466967)) (node (lf 134704470204565) (lf 891789696731340812) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089207) (lf 7305604285601620901902) (lf 2089207) (lf 2089207))) (node (node (lf 6862900449933387776138) (lf 107212853051420) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 1135009370343440442) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909938719) (lf 15838576691) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023743041) (lf 1071953478270435348) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597575) (lf 3457327) (lf 14899216478) (lf 1597575)) (node (lf 11745419427) (lf 139647305891884) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276964839618) (lf 810740296735686696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 130851011411976) (lf 7449976939) (lf 7449976939))) (node (node (lf 147336437276676) (lf 3342687) (lf 147336437276676) (lf 147336437276676)) (node (lf 855780697969049742) (lf 1026927930309902400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 123152819290184) (lf 14027448519) (lf 14027448519)) (node (lf 958547) (lf 122055186694156) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309074) (lf 13087408200) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564823) (lf 1135032459752079460) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 9932529684) (lf 16711950551) (lf 16711950551)) (node (lf 8255135803) (lf 891809492772634638) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 1026927927893983260) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 138548129792112) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918370892693662) (lf 936847139790258212) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195139) (lf 103364428267546) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8781532974780047196196) (lf 2483200005)) (node (lf 97318121824393) (lf 1116999921649516590) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 1116998268757737516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722712165) (lf 7305757404690416893960) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 434227) (lf 125357412614216) (lf 434227) (lf 434227)) (node (lf 1513271052884099144) (lf 9372063005305799114848) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2056371) (lf 7231970430594467725324) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 138548129915004) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1135043454868357240) (lf 12953526453) (lf 12953526453)) (node (lf 1007707) (lf 16577151002) (lf 1007707) (lf 1007707)) (node (lf 8658067517) (lf 936826796409225230) (lf 8658067517) (lf 8658067517))) (node (node (lf 10551960965571011592206) (lf 963877533244899358) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 756690502258327580) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 999907980940656710) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8707755000186771390490) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1071971072335528016) (lf 1543577607)) (node (lf 7181131823) (lf 1035926879670681652) (lf 7181131823) (lf 7181131823)) (node (lf 1679555) (lf 1144009971320029230) (lf 1679555) (lf 1679555)) (node (lf 130307833233612) (lf 8707863076682223829000) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7674638247921714299016) (lf 3539315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916265447589) (lf 1117009265149542484) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1112503466297262088) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 8781650055176219508748) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393353) (lf 954846693215076376) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 837761899331797032) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389402709) (lf 16577429564) (lf 8389402709) (lf 8389402709)) (node (lf 140204578824415) (lf 108861583835156) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 319523) (lf 107213658587176) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 9297969746852769595420) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 12617908284) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3375401) (lf 13154385988) (lf 286739)) (node (lf 1026913085091496068) (lf 13086818348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 9298275991627431346204) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 7305604282303086018568) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205152083657170948) (lf 3490135) (lf 8191291226307494019142) (lf 9740205152083657170948)) (node (lf 7449600047) (lf 1135014320964337722) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027648652) (lf 1008911877164236864) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 140203773255855) (lf 666609719254876172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801187861) (lf 107212988088350) (lf 46732801187861) (lf 46732801187861)) (node (lf 417815) (lf 123158389456992) (lf 417815) (lf 417815)) (node (lf 12618104422856248672278) (lf 1062947927746248716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836756623476) (lf 103363622961166) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 8043618172539877081226) (lf 878300893853155356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 1144019868133081152) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 15972810803) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590849) (lf 8707745989688981749780) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335443) (lf 3408183) (lf 891809494249029668) (lf 1335443)) (node (lf 15503515783) (lf 95666840338478) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 9371954888128416448552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960547) (lf 7674584199774221926408) (lf 7449960547) (lf 7449960547))) (node (node (lf 702640716170477700) (lf 3457381) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 107215269527616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 1144040757645852744) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 792723703766220812) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 117660831580246) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 126453166243942) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 738671706172063764) (lf 15101239449) (lf 15101239449)) (node (lf 16980598971) (lf 1071953477867782158) (lf 16980598971) (lf 16980598971))) (node (node (lf 846763051944411276) (lf 1116978478823964700) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100906021021) (lf 702645109585575960) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 135803646115920) (lf 8657838175) (lf 8657838175)) (node (lf 3293443) (lf 122056126218266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8707800041680603316260) (lf 10000343173)) (node (lf 97318121808009) (lf 878304193998700596) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453641) (lf 138546787188780) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662957) (lf 8191237149027105013768) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 79724190736521) (lf 3260783) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482931) (lf 136348770959432) (lf 1482931) (lf 1482931)) (node (lf 123159329751244) (lf 9372081032898448162936) (lf 123159329751244) (lf 123159329751244)) (node (lf 9224480056518695862450) (lf 7674728317161321299980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 702645114081869848) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526441) (lf 1144052853146370172) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 1071941381091909658) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 8781713106670514438158) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014032031887) (lf 1116979578335592478) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 837755296490553372) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918501) (lf 1112511167710609488) (lf 64328745918501) (lf 64328745918501)) (node (lf 3326221) (lf 8707863086577828479002) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3195211) (lf 130853695914094) (lf 9597689991)) (node (lf 1342130966965354530) (lf 1116999922052169780) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695939) (lf 9297996781644673400884) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 1062924287440945160) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 1144030862913814612) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9395658764) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 1071933685718958092) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 1026904287253135384) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 9664266284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567320846489043028) (lf 16577495108) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1148555360443678910) (lf 130851816718356) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1017911383462019235) (lf 1008898684836642856) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664705601592) (lf 9371783744745506291740) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497435301) (lf 630578723212591112) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490073) (lf 14899609694) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3506473) (lf 130855172161606) (lf 1106053)) (node (lf 1368103) (lf 125353654517804) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 86866250792990) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711983273) (lf 90169080578056) (lf 16711983273) (lf 16711983273))) (node (node (lf 756683911430455428) (lf 3244381) (lf 8707863110767084290118) (lf 756683911430455428)) (node (lf 11142328850567594819598) (lf 107215269199936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747535) (lf 1116998268758130752) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696787118) (lf 8707556834106585333772) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 83418980840616371656237060) (lf 9664225324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 1135030264486920288) (lf 1564857) (lf 1564857)) (node (lf 14430134471) (lf 12013649934) (lf 14430134471) (lf 14430134471)) (node (lf 2040053) (lf 122055320911886) (lf 2040053) (lf 2040053))) (node (node (lf 1946378261) (lf 878307490923020316) (lf 1946378261) (lf 1946378261)) (node (lf 33538661785629) (lf 138548129792072) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025162911) (lf 1048627) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926621089889) (lf 8191291198819703324692) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1089541) (lf 3522871) (lf 7231970443788607258660) (lf 1089541)) (node (lf 31338833158153) (lf 1008901983371526190) (lf 31338833158153) (lf 31338833158153)) (node (lf 47833655336967) (lf 98963563118636) (lf 47833655336967) (lf 47833655336967)) (node (lf 1007723) (lf 882802293115224072) (lf 1007723) (lf 1007723))) (node (node (lf 918820095354028164) (lf 3424615) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106114751733905) (lf 1135014321366990912) (lf 106114751733905) (lf 106114751733905)) (node (lf 14966972559) (lf 1135043453861691464) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 7674584201973245181964) (lf 2007267) (lf 2007267))) (node (node (lf 5838659603) (lf 125357412974692) (lf 5838659603) (lf 5838659603)) (node (lf 3825639465) (lf 1144040758518464614) (lf 3825639465) (lf 3825639465)) (node (lf 123159665344664) (lf 936830094340128788) (lf 123159665344664) (lf 123159665344664)) (node (lf 16846250171) (lf 882783600880680974) (lf 16846250171) (lf 16846250171))) (node (node (lf 846763051944411276) (lf 1144000076588236828) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905971869) (lf 810731500642664472) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101313232) (lf 1112497972228702268) (lf 15101313232) (lf 15101313232)) (node (lf 3482023) (lf 6936714446720102334490) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 936856486444400708) (lf 11074117765)) (node (lf 11342749833) (lf 107214463893556) (lf 11342749833) (lf 11342749833)) (node (lf 1477224663142137864) (lf 1135030259721961516) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13429734148749317144620) (lf 8191246156226359771144) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 3441009) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 139651063988296) (lf 1482805) (lf 1482805)) (node (lf 123159329751184) (lf 806225706286743560) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121131093) (lf 882782501369053196) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218440) (lf 107212584615960) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622825) (lf 810733704497758236) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 16577232932) (lf 16846119067) (lf 16846119067)) (node (lf 139105000128700) (lf 7231817312605183361044) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 122608365592719) (lf 107213658357800) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 1008892084880769052) (lf 12953575599) (lf 12953575599)) (node (lf 15906676963) (lf 5239505895649074839560) (lf 15906676963) (lf 15906676963)) (node (lf 3260687) (lf 103365099356196) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 882808889648119868) (lf 10134610055)) (node (lf 7315234853) (lf 864793392365174842) (lf 7315234853) (lf 7315234853)) (node (lf 1794243) (lf 1135006070465953844) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 7231763265011608305676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1026938372113596502) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 738667308125552652) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 7231790287708884205582) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707987) (lf 1116976279800709144) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 136349106503724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567320846488993820) (lf 16577511494) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 70927023841401) (lf 7231862348601457147924) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 55528357437477) (lf 107213658914856) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557171377) (lf 864776897878818844) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 6936615357632695353352) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244315) (lf 107764756545596) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 130855843250256) (lf 1597573)) (node (lf 11342766243) (lf 136348770959404) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 1144001175227007006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136354878750888) (lf 108860778528776) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1155211) (lf 3162463) (lf 8781650092559614853200) (lf 1155211)) (node (lf 131404458762415) (lf 963877535526600768) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 62129856946257) (lf 103363488743436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 107214867136570) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 125353654616164) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 846754799298174990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 792723703900438542) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537050976269) (lf 963856091493089308) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919622172) (lf 1144037460319125600) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161194702) (lf 846766897885577252) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 116061638510497148659695712) (lf 8707863083279293595668) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 4630585349) (lf 3178813) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 1333096278779019272) (lf 1035923581135798318) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 98531217821735768159698950) (lf 1008908577555300396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943843) (lf 1062946278210371592) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430770703) (lf 3178861) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 105564995960976) (lf 116561319460936) (lf 105564995960976) (lf 105564995960976)) (node (lf 62127843434569) (lf 1117015860944175200) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 738667313292935180) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 9664593987) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 138547794247792) (lf 4362543129) (lf 4362543129)) (node (lf 136354475966616) (lf 98416223846420) (lf 136354475966616) (lf 136354475966616)) (node (lf 70926889607277) (lf 8781541969884674048014) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 34636696870927) (lf 86865915248670) (lf 34636696870927) (lf 34636696870927)) (node (lf 1135012671898730652) (lf 9371954879332323426328) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15369789603) (lf 1071964475467087940) (lf 15369789603) (lf 15369789603)) (node (lf 3211529) (lf 8191237158922709663770) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 999907980739330118) (lf 13221798021)) (node (lf 12416524425) (lf 1008905281906409524) (lf 12416524425) (lf 12416524425)) (node (lf 876611) (lf 1144052852273938476) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 8191291192222633558024) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 114910844559501) (lf 3391859) (lf 114910844559501) (lf 114910844559501)) (node (lf 93089501971846011145191444) (lf 1026937276360065108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107603027) (lf 98418102960136) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 891789700623810572) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893321) (lf 864774700667502616) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 1134992877669023772) (lf 4094124059) (lf 4094124059)) (node (lf 6510305309) (lf 2023600) (lf 6510305309) (lf 6510305309)) (node (lf 2089087) (lf 90169885884436) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 837761898996252712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325087) (lf 1134992876326191132) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 6051162634893771505672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473683) (lf 122056797306916) (lf 3473683) (lf 3473683)))) (node (node (node (lf 13356032135) (lf 3260753) (lf 8191246189211708604484) (lf 13356032135)) (node (lf 33538124849165) (lf 1008908580441292858) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925259) (lf 9150611980239078457396) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834702) (lf 8781289767206029213708) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1135024766928781398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 96766419460108) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040503) (lf 8707529813608332689422) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426366930962) (lf 1144021517937393688) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026781) (lf 98965710766132) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690034719) (lf 16577593424) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023808625) (lf 8781388850795878055956) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 1116978477548503068) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012120989734) (lf 81372987424776) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359007) (lf 129754989428796) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p43124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c45198a2e92b3257c3c9878712f225644be512f95321e4c3c38aeb12b22bba519c0a3013e398a517c9950f261e1c4d989b712b31ca41f287708867027c05080190042026407180a31d2a06c48978433145e25645198989010a44fe0858dfea25f1c1405180a1005600a40108019066e0cf41a0895b12be0b3c18082ff07ea083c0ef8611029608c41984e958146027c0148019025204940da83b1057510ce23a8021005a110c00c846d0852028c04f81b10866258c55e89991cc7042c6f1cf5308af066c7414433843210cc4b38ad9010a44ba219c21908fe11d42198457047e08e404281f112d60c044ad81f9021e25bc308869512e219dc2ffc4351f29115e10c80a3013e203c40887bb0f6a22cc4428457010a25ac26e85ff12e218444b786df082e13e43dbc1a1032e3a522ffc7030cee10d42ff4457902e1ee443588150f6e1fb422a8457082e378c4b7896b0c2210d44b84de382160562219c94f133e0214381813509ba08fc40788170f761ee4443886b0a22115c21a8417135218444d242ad88ea11b4051809f08660ab42678acb13ea2cec52085330a5a149c10c897315c62be41a08085026a08fc40a87b70fda0554081810b036226aa156cde3086611fc23a8a411cc62cec34a86970e36184430482ac9b431ee43f742ad963e11b400c802d08562b2c4fa847f0056008450d82bd0576199c10781f707b636844b980990559368638280a1013e14c457180e5082e057c6d083309cc7398c59d513d81ca250a89dcb47223a2a22156c085055944e616887070e6a1b3a89bc09f1d9e09f48434ecd813e11442278ecd04fa420289ac31f0d9d44ce16782fc9cc7398c04f80a10106039449e4301859e0c02731c0210032398c29991329cc7028c04f8b0b226a14c45718e631d8a06c42b489aa9cc72c2c2d98e62a26b008400c9133813244c449e4e638142398c1488dfaa263028404f80e4a25f04d411f88150f6e1fb40ab512d88ea11b40108019012e02646fc912b8a66133a894c7290ea5449e4929035810a241257bcaf7082e2b62762c02100323abe0b180989ca309d413b8ec49c9f098c5444e4ba06a09f475744338866378a706c085124937e6050809f01d1378e23a846d0142027c01080191676378c04c80970a66133c0744de38142027c071893c903722cc47f87e88867393c23a846d0142027c4fa8b3b0866020c565808512e624f429984cf01c91ea60fb8238886710cc56547a5916623fc40744338e0a27d414f866f08fe11d421986110d222cbc380821b127a0ad4556833d047e203c40a87bb0f6e22cc3f685ff086a2be4293852b161625cc3ca8b3f02ae1ca409987710b3a2732219c7170e360a6c14f80210032187434686070c022d0c2198099012e14cc15a8b0b086f1e24556443396860a1c2198b0b0f1244a2219cb1f08da0064016842b0e0a11fc23e80a1013e00a401085330a5a149c5718af909da105c7258de319c237e421b843306621b3c0a581bb01821f443e987a50f5222fc40d8e0d0e7a198c39d8e5106ba09f4316826c9c1b028c706809f1bc62cfc3978a8506be39143a78e51224709f431686589c9f11f423a846d014200b401080191596449c384822d055e0f5c1f283e313ea2cec5568b43139a1844891842b163e2c2c299852d0a4e02644b98ae315f216a404284170b12393a894caad056a24f2893c0a1055627d459d8b2f04361c14380893d056a2ab419e9123161614cc296852712e62b8c57c8085026a10d426e823f0a22203c892c8ff110d448e3ca8789167e2d0c1f291218e521dba88fc09f223e09d4156511f9bce378c2258de4855b027c6ef827d1c650aae155832505591f960f582308ebb23443f246bd85a20dc435e833085f70b3c17d47598eba1ad43ac511d85a21cbc1ba484985a20dba200c6f10eb50fc61e483f10626437442443fd88020c5c1fe511b992a330c3cc8cc69993325c664877d199544661ed8770a22f027c02a80b0a22b14642215113813e123402b80b2a223230c42bc8eb10ad144e3818512a15f01648574825852e0c4c412910f91e220c2222c40f0889443604f8059091602ca413c8db104d04ee09e813b0b4211f401a40c981420322885c355216942f604f90bca21323dc40c47ad81521f243d688570839441e1a383faa20b1f2c881c8d11131440620285d1083943fe20285d10096107287ec229044e1a5240fc6ef0d9d1ec63d8881ea1f718e424050f98096101420e820321ef216c405c8a5101543d62a786cea1e712ac25682aea1e318e433350ef91f2206a876c0bd2183430440d50eb895a134a874c553090142ee02190bb0151439e012801d21cb097404b50e38ac2196a870c35107fd222628786b11112437e47d88de90bf23dc42f50dd91fe20b286dc287057943661278096a1af206447b87c4a1ab01b405e50d384ae025a868c485219f12ac26950cd87ce1ca485b50cb88b609aa864c7c5218f23dc3e850c591ee1fca861c7f5218323e43e950bf918e22943e650bd890e02ca85dc1ff0f922026475880889b312b406444d789ae119426c50b989ba143a85bc7070b321dc285ac709044a0cc2859c3e10e6a0dca858c4b9019942be245842aa15b1c1c34690ab845a183a854c5b90ba9429e19a82c703f60e3417050a584b6092419850a38b7217ea387c6fd0e1d) (q (ReplayFast.packedGroup 6 0x1e343c0915aa2bb00a400c87290eae1bc43798128a2b711fc2368b43167e1d64394866722b31bbc3ab515796161dfc58c5155a29e29fc4f780a3013e06d44d0838916161dfc3c58b19162a44ec3948e3514bd454e3cb8781168545466d088f486070b3c18151438db2450a8a7c0a3146f0b4451b514d847e1c4c479c81511b623ca8a5c2cf068e0bfa8a4c797228f1e6c556514385c64506414913f8f6a23bc389513d94be44ee1a186fd058e1b640fa91318e260b8449088ee9fa30f9c0ec41df87b207620edc1db064e077a7aec1a11eab065c7484de38146027c6f14e958d861d4a4bbc7570a0a04a21cdc9af14da028c4bb839b070a44ea4bbc9af14da028c04f8029003225dc09181091d0e398e0cd8f549c6b1bcc3ab4df98e521d5a5a3c27d1ed92bce1ed83fe946f0f541b74a2f8df20ecc3ab49f9911a22e646d88b893d31fac0a948dd8f76237435849d9a24a1fa23f5c7eb124323ec41449058e6a1dc2426c7bb105a0c4a409c84d11e2204a22bc8ff11650ab60a9831321ba1fa211dc0a1013e16d4072413b855a08ec4fc84570276241448848d991b6236209dc7050a6614ac4f7879d0f2227844fe83db0e5204ec3b8490588ae2414050809f146d241638d847508da028c050809f099e16d4299852d0a4e254c70689e901c628bc74a81b11cc6260a22bc47f08ea028c050809f14021e143c389ef13c214cc29689531c1a27a448880e3056a1a5c4ec8e95036219e44c1810b0867115c7ae423b855a10cc11d890516961e143c3877916222ac45a3894308fa11d423680a1013e00b40148021003203940748e0d0c42188c1a8852f0a5210a427684431c692416050809f120a27244908df90f0e2bcc5504df98142027c58c8af38a6628de70680e493931e743c28ab8924324843c3894a920b2414299852b1392274e4a587851261272623e84750b3e028c050809f1bf244c415a8ec502be076c0d889c90f0a274c56a8b010982160c80d49c988fe11d434b847d0b3e028c04f89a1139228dc58c8af30cf21624773819b1fa12416050809f1c1a03944824e37949a289c1318a90920b028c04f890512961e143bc8931128e14b449280851c6e449e1da81b49c6f24a4482802900322424092913e948b1ca449cc6670ea5245640a88db0fd908ee5228e0d047638dc21982ad227a2454050809f01ca24c248ace0d0142027c3c889150e5203944a349158f221c6c70683db0e0e11fc23a80a1013e1dc43b791410d2a24542608925056a039a48ac47f08ea1a54010802d222a449c48a82b505360cc428d9143124a021472a8939086a24b248ac0a1013e00ac00c83f901ce24144a389250766021448d820b122a07d4717512781420c8467282a7056a449a8a0c70707b61dbc38d8e0d0d1a028404f83ff01ca0af289ece0d0e0e2c4429e89770a7e18843118acf0f221bd427385bd098202145a38ce51c9f1ca43674e0d8042006404c4a45847638dc1ed82ad004200641a88e0d02be025c1ff83fb056a393c8a08b110f222912727c70708fe11d43b887730d8e451434a4a45943e29145a383a91c9d38362198e37226208ec1ed8707055a250c295813b0ee21ca44988791128d2c265798b09086a2b0a09dc47d08ea028c050802d0056008400c85a10276076211dce3707b610cc23a80a1013e00b40108e0d06a214cc29785290c42188c2218afd15ce16f48568a45043244f43818707014602840418ec502be07644e781390476203c3dd8887217215e43b887730d8e45163048330847708fc11d833703e229b4897c6f7060138360108019013238dc21980a1013e03944a183db0052006438d852d07f644bc0928e0d2287027c05080e51209383604f80a101ca383404f80a101ca24a489f8908a25f028c04f802900320ec409481b0a25b0aec81ac70707ca1dc43b986c705360cc271bc70708660ab481a83e51c6e256489787290ee244b48a0c47d08ea028c0508021003202640af852b03b21682896c0a1013e03948a1809f014203944904e37a06a10cc050809f0042006471b912d0a66026407282c2945f0f9438387710d8e28ba896c3e50e0e0ab45588793168e1ca43b7868d0c4138de050809f01d238da81ac433055a450416091451c6f250c23a846d005a008400c85330a5a149c89684290886249481a8e3b1c72112c71b51459242450e3ce8930a283028404f82bb01d144be897879d0f222ad2897caa10f262c524accab10f3a2c42219c2ad08ea11b426785b508661884384895922822ac43c98b470e521db43b8868d07c244ba8a0c6210e120f6c88c87730e6a1a34897ca89148a098c50f4959855a10cc31086230b7a1c2423a846d099e134c23f847d005a00a4010801916961e1c3bc8ab1168e2564297852906a210a427684431c6a0ffc19283d70d2e183a71ac6ef0b7a1c2423f84750056006415a86970c1e0c8419286cf07f61d3c1d98979841617c24accb4b159e188c23f84750142027c0108019013225dc0718085056a291434b8a1f0cf237b413e82751cda179471a443388ea11b426785b509a612ec05180a1013e00a401080190e0a1c6c38b85330a5a149c04c80e308660ad4897895912f204a409282cf036a0edc51791410f261de455c5141956a1e1c5a74a2f81460284014802107ca1dcc0ef829b02960cc24bcc0a3013e) (ReplayFast.packedGroup 6 0xc3c36b86fd0e2623bc3da882905c6246a0efc1570a5e077c4cd8529133e04ec36b898306861bf44cc871311da1eec443894f1321077e3dc81570a5214bc09d80a1013e077c6f1815d02ca058c416850d0b6e243448880e322de0d0c89681390dfa260436b871311da1eec44390b90b122ae43cc8b42924b1c1c394876c922311b423a84d2921b2a743cc8af88a1b15e42da823b125a2444492850d125120b60ab813b0a5e14a46f18163105a16d411d8953121a16644c08947153a1e0c580498195de1e0c54c4953937627842cc87831401251e2bc890d0b32143456a8783152914361a184dd0dae1bf438988ed11de1eec3da8887110a143427c88b3889a20e62258e20905b028c05081db14f9077e3dc8de302ae0d440ef852f003211b401684290a5211d4010844308fa028c014816302560ecc8a783fb07b60f642d4882d13ca27b44ef8a01137605b42c48fbf1f8a1134709482d805200640ab852f02560d4437983b307f60f5c1ec83db06520c948a7802d0a5211d4010844302760d0c23a847f0eae1b0c71b86970efe183c5718a41139a2a1457c8b2f0dae19f409c8589059222ca0efc7b902ae14bc09d80290032378c0958aeb0276077c55a4823889a33620efc13b1bc6208c0ef856d169d208e09d86d702ae05740b282cf13fa0d0c0b186fd0e0e45b41ed89b306620fec10b8379128e08ec52491190ee62a341e6871d0cde1c4c16488ed0f76208c4168839052e0c4c1b28263037a26f24a3c56d128d1ee63dc86a713051ee60ab85290a5e04ec37e83430f721a9c4cd8999133e1b5c38988ed0f76221c4a7c4dd0dfa253c21a89a90e12254c4c08139217215e42c489b70e5244644ca87991355254e05180a103b604f42cc81d9136e0f643c18994929f028c05085110a1a04e42bc81db13011fbe7518ea108963a923dcc13b13221a9e051809f1eb9055e09d894f02ae1a9c5a7878b16851a9e09d815703bf1dfc3bb8b3e82af253c09d815712fa1dfc4b9415782ae253c09d8a23010a26320abc13b068a254c8aa802900321a9c51681570206048c092815507660d1c29083fb07b245920abc95302760d143538a2d01460284517815702aa04bc0998de303be26020abc95302760d143538a2d129e028c05087b907b2076409781568f730d143dc89b70efe26aa3dcc109138204cc0ab46a782760d1437e87ef0f7223d435386d70e251a9e4a986a7145a00a400c8125133628bc8b38a58945f0b3c1d983470de60bfa353c7ef0f7223d409d834512a6253c8aa870d0dfa1bc4353877f0e261b643118a73059e0ecc1a382fd0bca1d62353cb430a421a9a516c0a3013e449a353c7ef0f7223d43f487bb110e0d1437e80a301422be438981350d4e143c2bc858903b62732511c94f027628043bf89f4931b2b543bf8aca92ab028c04f810b12aa06dc4ca4955821604348b84953929e455409d8953020626144aa87990f062d0a4aacab912be25544f049858146027c0148019024a04a41db81b492ab0d1437e80a30142148454a8a9d010a04d40aa87e90fde1eec3dc888711ea1c4c353850f0af216240ed89c292a7262404f80a303621e0c4c289b6929f04ec8aa8a230146027c51685b522e6253c4a989e107b625548ae83fb036a0d1c8b4495592a600a400c83b5076645aa4a7c13b22aa288c51685b50b3215e42ca9173129e29f44c4895522b92626051809f036226544c2cf5d1bc52556051809f12aa29441db83ad05e6265453b8a0902da3a444b3c2751f4525561bc913b1411253e39480290032253c8b2898d13121bc4517875713820de41da81231309253e39483db0146027c4aa915d07f606d43ab8347129e1bc44ad8de3021e259a4aac3790766256c89d8954931b1ca4050809f0052008400c813313121bc4517875701320de41da80e50246246c4c2d167227626124c4c7290e0e0f6c3b7866f13660d0c014801914660ed41d98125131a262416386d922ce1a3445989a894670f6c39486fd0146027c8ae83fb036a1d5c1a386d10e2623b43dd8887131a459c4cd90b9133d262604f80a303620ecc4c4898d94b228cc4c651738142027c01080190f3224f404c80e4945b1ca438391190ee20f841f28a2ca2df27843cc89f4945b28b43cc8a8522de2902516ca77145a098c5045171932a0edc5284a7d93861e644e649c5814602847788f6b03823d4a459c6fd04361c4c47687bb105a221c45983130bf61ab42878a7d079e27128b0c8ff11d9288e5119160a2df098c50d516182762ad655a878f0f162ab255acb3f0f322ad28a6c3430dfa453240ac8db1029288e09d916114461e2c50d516187b604ec8b78a4922c12bae575878b15c5292652480a1056a0ffc18c82a6a2df0f6c4d9813b04c62a328b6c0a3014216640ed49b381460b4439a8376932326cc3c589aa93130d1437e82c70db2459c4c48991130208641e68133062620b43dd88ed0e2545ae091916993b6260c8b3c1091bc527f64fe878b13e9459609a813313892926520878b149145864a3878b127945568aa8a1302761e5c50d9155827645548b0916395421e645855161a29204ea8adc3e70a2a16828aac13b22aa2c5658a8b0b0f1a2cfa58ac78b0f2e2c52546ca8d0f162a128aac13b22aa0de41d9915b22bf44ec52f879714d1456e09d89ef0f2e27d28aad1550f2e))) (q (ReplayFast.packedGroup 6 0x2a54221842915521a4454c8a9d154a10d433a841721050b8e0ef80e7027611fc23e847508da00b4010801903760b8c55886150a5a149c30b8a95088610a45548a99153a10dc5528435157216a420b858920fd0b8e0ef80e702761dfc55c87070e520b8c2908a9d08ea00840168443152a1bc43a9847f08da262427e86670c2617942eb8aa914121b3c21a86d085c71ca4383847f08fa11b4016802915320b8c54e84ed02720fb42bc894706762944379875309f3199c16784db8bae1b3a1f6ca9905c62a7426e802d005211f427686d70dfa028c04f83ed0d4e184c3798aa5152a294420b833b0e2623bc3da888509f2040c08781b113290b8e36b87290e0e1bf42948595152a257c3b8892507da0d1419386070c261c4c28f8aa511de136c20b87b5110a13e4081895483bf039c09d879905c6077a3dcc0a3013e26143dc42e38e521c1c23e84750146027c016802900420b8c37786170c262b3c599844507da16543a98afd0bca175c21a8a1f0da21b3c27684fd0f7308ec44346d1813e369413a8d0887db1ca4383847f08ea2562171c47f08da10dc30a82e315120f1c59187b90da21bcc536837b066a1eec41487b510960fb2443c1b1135d1eee8538a1e8a1b27a428647b98e5211fc23689388d4f1ca43838771124a0c7c2e9c6010d9d10de39486190dce254c3a941df8f0e1e64073813b08fe11d4236802d004200645a586150a6614b4293861708562b542228691166e25f45778b0116561c042dc86df09ba10d409a84170a22420c443869d0f7622ac2e940e781ce10dc01084750276039c35387050dce1854222802d08fe00ac30b85c508da006421589bb0142077c34a83e504420a9c128825d0566199c49e89810f72284c3ce8a0893032a543ce8ac28f73447c76691371366113413b904881cf04ec073861713222cec4c087b8932304ec073861713021ee44c8498188fe11d4050870707b644844c0896d84420ac415340e7827626ec073893d0142027c15b80e881cf039c236847f0cce00641d9802b04260ea41bc89a1135225b45368b2303f6193c7f0496d8f2e29fc52f8b0505921b644b649bb88ea11b426749b3813e3b8c13a904e9353287c3cb8a12934304ec073846d07660ed423a84cf13420064015821302760d3c050809f00420ffc074832507b6098404a8163126208ec3c289b6934311d430a870508fe0fd415882b70d2a44844e9499196961e145884943858e1b644a149838a3216824b6c1fb12871bf419d91309253098419283fe83bf1ca43b791350e5211f423a892522b61dba073c13b01ce0b3c1a486f305fa081c23f846d0cce1d62073c0a3223a04ec23f847508da00b400c81df12521b9c30b8429099e25b4073894314d22a145718acb163e105c50d838303f640da4b6c6e70e52254c3aa49598ee224944a5c3e50d29250e00c846d005a10a4051911d08fe00ac33382130eaa252c3948785144e2cac56a8a9114e62bbc1c1864f082e41ca494c13b0d4e0d3c4ac892916221e144a18b4a9253256401580191306084c494495980560064494899104251a9e3538b0b228e2cea353c9590d4e1e5c55049298146447409d89291322260c588878512da2d2a4c1c13b08fe11d43dc86a70f2e1c1c39489831541264609d847f08ea2c2c59d879b0f722ab4383872913070d3c1ed876f07f20ac44c0c6130d2924a64a589290f2e1e6c4c08aad069e0fe41ed87b8925311b423f8667151229b45918a1f12522cea4c0c94b0d4e1e5c5428aad14360ac41318a40929711b423f866714fe297c5858b05142624a60fd83830c9e40ea353c7990f362c2a0efc0a3013e06d40ef4437886e2a844948b18886f272421b8b4281cf028404f825704a2039c498894b0f0a24f20efc6f1014644740ef8df90d4d25b659d8959069e250e1ed83f9056e250a4a9c6170ccd24a63c38b0a8d4f04ec23e8475005a008449486a70a62148c221859f0c2a26044a98a7f14be26844b68b09070a04247c4498188ea00840168443152229cc4db8b0115aa25f459b8385021210d47c449538f0a25cc57c8a6913562a140848581070a3e2a4a7c5e3085524a60148019024614c4353cb1116961e1459d41df8de21d5c39487b882af1a543098666827704ec0ab91491251055e09d89290f021e5c35381df02ae0d444fa8b4307b60fec1bc83b322be286a4a3c6fd0dae42e43899161110d24b61da83fa92531a9c0ef8157027627bc494915706a20f6c1fd8379076644f450949298276077c8b1491b8472244618990dd101d2436379830091db0724189910f100120b6539810f15dd1ee68a991568d4f04ec0ef8b1484771a9c6f141df82ae04ec051809f03be08ec0d842e387c226ca11dc0a3014208ec0ed85290a5e040c08d82e30dae1b6452c42e38f721bf441689db227e0b1c051809f05c520b63dc8475004200b422186fd061e270452c8a5514ba04e426e871311da23bc3dd87b5110e221485c851109f216242268435082e29cc5338a630b7a42b4515821922990c3e16386fd0146027c38988ef0f6a0b8e41482e306f206d211dc5290a5e1bf4051809f036a06c41bc81030236058c11d87b9061e29641639142861f1ee437e86d7105a1c4c47687bb110e0c3c2868a5c905b1b5c3dc86fd22811ee61a1833b13b5143616382e2861f15e437e90b9060e) (q (ReplayFast.packedGroup 6 0xcc2106c215003a0832561c1cb06612af6007817e9403280424d849d213d2ae612f8330956b04a40d94ab19d4a06647d648378626214441b47f591f21fd2556c19d1f592aa60178128954314fc311910b0c312a7631186210b7a183a54cc6e70ea92a56028825704292a4620684830851299e050855303a2299a546ce9f1513066c7d34a858f7e29fe47c87c694fb16d42674a77881a017c2154a738e8641da4e1c0a3138529b616890b291332264468885894d31d144de4a678312008c0634a2d8e661dc240cca2d1031298e037804f012527360d2819d1d21116e22d845913990dce1688372939b1d344e64a5f8bd6084252ec74d0cb122de47888b694b3005c5244a5589ce1b3a4e6c9cd0cb1237e46f86b094a305fc007826e949b00941074a49804a082a401c8a9100529062b888c1912a21ea047c8c111f221ea046c08f0002023251fc1150fc723ac3f14a3381e205fa3f9c7f3145b23dc429488b91e2222a515c22105510dc61688370944f028403780d7018d288e03780cf0191287e037804d019e025a50dc4811427190431f86ce94131034029842a940327f484984a1211d27f624b8495213127d6018848093df053409249ed8ed616924f4c72f06e1279620986ce93c316bc2b943f9869e0fe24efc2ed0251276e88488be93a71d645bc484391a2210a3e7c8470f9d225647c8894939f0d7c5c349cd918a440c2b949c9813e01bc06780c6938b103424580590bd610aa4dec0391379270e07c85530311270601c80a8937b116c4c849b78e161c1c2d449b388d211944d7c70b0e0e167a4d5c46b08ca26a63038694934316cc80c499f8072022a4cdc125076204a23fcc8d10ff126660298098932b08b4154499192e602a24c6c503024926263a68285034a196485f80aa9303119c236897d85aa0b4c01a4973a17e19624b8c607088925be2d9900e8a1b011428640298052006c24680b692db097c0b0809892d7086c85148c7914a231a4b1c48b016d169e02f842c8b47169c23885a2920b1c1c1f089048ee31c1c3b8495f80a610b24adc2cf02360d2c17f436f85a20dba4acc1e52175255604487d18fa223dc3de495383363a724a7c609046124f63e7862d108e21de43b846292731a9c43d48fd808a23be0548887898a22163e7884711050dbe1ef836e90ab02a43e4808b0f8323ac3e0484b8fa620b647c88c0905314a42d447bb87b60d4c1ff436585920d923dcc31b062e07623dac8ff11f91c562a581c102f51b6627c80a88da31f4c353c8f910a919e60bd85ffa18a1f12286c0a7083613e63e7884710b911d60cd80a6886f101c24f806d087602ec219c86311d61f521f6c89f11ee21e21cdc27d066b127c03680ab061f432405d42fd82c60252171c6fd0e2908ee09c894683bf066c7ab4157875a4472073c19b1c1100b6073813b0146027c0ab81df155a00b429686f10a5e148459d897315f20d143c1813516861ca43ab837904760edc53486d90362040c286423b935608ec37887290ea61c1c297847f08da00a400c84fd09f2048a016c0a3013e00b40d8802d02ae04ec07381df155a040c57180a3013e06d44c283b70a6629a459d83350dc60c3a016c1570276039c0ef8aad08fe11f4236802d005200644d5823b024a04ac2998529059e1bcc59d84ed0f062d0c38387290ea61b3c2eb866683bf28b44d581df05c61d6423f846d0052006411d82fd02550b8e51689ab005200641d9812b0475077e51689ab005200642978433005a14bc3788a2d08fe11b401480190eae1d6436282fd0246253c284415781ce04ec23f847508da0284014801903be28b4171852d0de214bc0ab83ed0eb20bf4091839b07ae25b217ec2fd0ccd0e6e051911d145a28bc1cd877f1c6d0fb651683ed00520064219c3b3024608ea0abc7070e520f6c3a9896d02ae4482171c13b03be0d3c516802900320b8c1ed83fb07fe0ecc15b812b04762422171c1df145a04ec014801905c6185c17e812b145a08ec1f6c9af0efe26da17ec6ef069e0b3c1d9820705f90b8e09d81df069e039c516846d005a00a400c842f05c61dfc4db8aef1656263420b83ed02560b3c37983b305fa09441fe43ed945e20b47b242e3945a11fc23e8475014200a400c8433037610dc34886a707da049451787b90a4e16a433c85ff15ba2bbc55e82e315b119e623a847f0d2228b44d28999136e0b8c4cf45ff938a042c087895a886f00b42368019085e18545738b23159e105c3dc8b4b037611f423a852915fa16a42c490088867028c05084330c2a273c1ec81d9027a1ee2219c02d08da00642178a2d08fe11d405080290d220fb43538125145e17fc526897d14e62bbc5958b370cee043421b84328bff28b401480190d4e04945178475004219e421984450c32149c36882e314c62c7456e896f021a17fa368c02900320494016846d085e25ac4cf8ad915ee042c7c846798cf219d451f46a78a661862219ca2d005200640928a2f0052006409280a3013e295455e899912c6043421942e388ea00b4010850b089211b400c842f145a00a430c8533024a28bc35384350cea0b8a353ca3f14ce2b844b88679021a10de20b8f9087db0ac415542e38146027c76e90831f923e5420b81931335077e0ef80e7027611fc23a846d005a008400c82e31386433455c877f1562185429685270c2e) (ReplayFast.packedGroup 6 0x263602e898c95fb122457e51b9850e46de31c89a8a337128c8cd51b581f613b28d9c02f041d2b662528ad895fb17bc53b443395fa0bfa096c43b08662cfa093c12d0036049a8d8c9c1150a267a8d7c5550d9d46b62dc821b0bf61b7c45a88ad0ba946ae12882bca35309448d3c05b041e00bc09251a587ba236a8d1c633106146768ce80a6a343068427b850ca33f1a9c3e09165a2ca27028cec7c90f8202228cdc1c10175466613a89c1232f1f148638ae0a2a7014c8a948f98f9a1f143d890c711f146562f18a08a32713dc20d51918fa629fc055518f8f46461a8c6c5e311a1462e39e8662a31344248c3c7c50159461602f85ef085d460e1f087350ee9136e2f084daa3030f943b748af8baa22bc43750cba196299a570c4a515c145fe232917d88e6199a417c8b9105d45ee281842ea2f31fe423151778b8e199a8bac40500d611343d9885d083545ce2a588770ffa05ea8b8c63d0c7645be27d85010d9d45b62a4817ea2d721748b4c7cf014d459e21c841b10be214a8b2c045089a2b3c8b1c1f7083945862f28666a2bf014c8aec5030851456e3788756a2af12242f18666a26f44dc8a7515580ae02ba85dc0492175454e03a80948f5f231c3d7514f81e2065c0bd51498ba203c4202862d03ca118c43b886d0ff2203442b817b0406043c20f51478282051401a5143a18e02ea8a0c7f90fae02ea89fc6f50a1144f63258574a26f1fcc827513583ca09aa898c6c90be144b63038440a24f214c2a48830a1d312d4874512180ea00d288fc5250885446628c8440a22b18b40f2910f8f6621da885c62d10692c8e591841ca1bf113420d50dd906222fa86ad0b304d542ee32b9111209d42e63f388c8a167208443b45db83da176a858c8cb116942be148826aa1571f1405550a78a1610fa851c54310ed427e2a4817ca13313fc367509383420104056507f8c121a5283bc4610ae5413e27b841e9f1743142a48f8b02f53efe2a188309f2343142a4817f1f1700444184f5d8a9228ca049c05101253d5e2f9875f0cfd024e12780929d9b0d741374e3781f206226f1c039014d2e1e2e3861c969f42941604b4b8c5a20c24d4c4b113512d0e2a5867895ef019405d4ae78542032a2edc5db0c021712570c06515b30a4405e4a6780ca02f2500c4b300f603324fec0f9024927b64a7833093d3095c04c49718b4a25b639a83e106e125ae0e08715001202ea481c02f0245096603d8850848f091c12c833091ff12cc03d80c691f701943e290c7017923e605e800b04d523de01c8ae68f5b01143d64679808219e2478c49315c123ae2498ad891d3101457b48e7809e25b2472c4b513d9238e380896a91c312bc88a48df8e02428a2fec7010bf917ee38085fa8837101420d441f880a107a20cc40508311076202841c8a1f1c0c28747118e0642e237ec6fd0e211c4e37e87128a231c0c28847658dfe1d923b1c6ff0ec510fe203843e887b101c21e443b880e10ea16fc2c705bd0b8616382e085cb0b1c1724439880e10e246dc2d113d121c64388a00915312dc5334871892627f2428c4b112e120f6428883c8fe321443f8484791e221c23efc8f10fbd1ece42387b29043211c410480d908e20323fec8470ff91f9e42387e68fb7211c3ed483591f220d200ac8f90029201e47c8806911f22a4447486b915221aa457c8db115d232e47d88de8f4f23ec3d348ad91f622b241dc8fb10751ffe47f87fe914b22944814845914a2112372c8eb0dc91eae47587aa90c723ac431483191ee20c23d1c8f70f45227e47b88ca90eb23dc44f46e591d21b92358c8e70d6121ce47286b090e32384358486f91c61ac2231c87308c521b64388462906b21bc231483390ea118a418c86d08c50c4e41a8312905f20cc18947df90620c4a3eec82f062503d63ef80f48f4f1f7407a40158f4e00523d9c7b300291ebe3d780148f571eac00a47a38f46005259fc49f21a9257e206895e92c7027c4b14b3b8e0e44822d3c40d0b4d2cde38391188317028c0c541878146061a0c6c0a30319063e051818e8893103c2244441881e1102062c0a101892cce05090b0819b0284066476d8e0e1db21bbc2d106ed0dd616883748eeb1c1c3ba476f8e0e1dba0c4c0a3031113b620884ec816b027c05a40b7813e02da057c09f015d10a620684288ee71c1c3b9410185aa040217fc2cf05fd2cbe38490aa8c1f1c243074447881e111a221c40f0885171620985c4884f1034213442f881a10ba216c40d085910ae206842a83df0b4c0f740cb8142032a063c0a1018d136605084d88167027c05940b1813e02c228fc70b0a3d289e2568a2691a3103485748cf8d06163c46788a391a2228a33cc19301e219e40564b238d4e1efa58ec251041d2c662588480962b12bc4c14b1185320cc2469c8a511a52c2e2ec85e70d9d2c263b08682960b12e4580c2a10d291f1e47c87c695fb016c1074af980da101c3df87d310c2022404580bb017a10e409a83d304322b9a57bc045050617443d647c78f8e2bba575c07115d52bbe13e80a895d701cc1984ae7933e022448dc341123519762e3865c8f4b1e9411c4ae3a222195a56ec44b008a2b742634ae180722b823e1c8470f852b8656c8add90f629fc0534ad9889e131a04ec25d0137026c00b809c95ab1d342b94acf80d6267a565c3130d62437c417421584aa)))) (q (q (ReplayFast.packedGroup 6 0x11f623b847d064602044be51d9a3b21c568618714a65b2bac04c532b8036005c0a553298f8a02a2993c627092e20c2187c065061d16460dd850b0b214c960dd85a0a64706843149321a20a15c291ed23d10f54c7e2a1849510694c76036843aa6370f8c1545319890e134a98bc095012e08849175315a20615da90ec1d1243a009c063523b809a48ea989c4ad09a14c463b0858e92e725cc056530f80da10e27aecf5d022a0e1c2ba530d8e9a15d28a7c549229d4c2e44c8574a6131ff444e530788364c1644c8570848f073c0e58246a607221426453018072019453380bb133e02241e98133043223da94cc2e9024518ae316826e8c53010494c41bf80d610e20dec03f080a152443d887910fa1a9c41a90c70f82106c314862b0176022404584f509e2232c0de81bf068208643ee52ff9272106a97ec19b25f70114053513d880a011427b81a1014e1f143e487cb1062215c881913d083d4be625c80c8a477123491d52f78972288a3f5c0990a56110a336c2e50fd6055211ec21b04791996332846b0cd94536042914ca5eb1ca4979c595166d4bc62a9818a844f00d44be822706611cb6395872d09014bbe00b802504254bb62a18832a5d7112c26252e9880a11443d652e787620fea3b1c07b0966032238fc71f0ec5454603a84430a52025237ec6d702a6454437e52e589062822971c3b712b54b8624c84c7252602f296fc6390cd14b763948770a5b7037c05a52d9890a133a4f0c54313c14b5e0e0854b24ea02ea3d2c7c914fe215c88087a508394b5602192d3850602a2968c5ad09854aee2628235026a4aea967c4710d354b3694688eaa5970f9c3ba52c98b661a8426152c7a192490a962c4ed239d4b0e03680baa583189495fc73d0cd14af6261855d0ca94aee2d685b30d59235e14887d3167d22de02b80b28d5b1a9446b88b7111617ec356850ea573079c10e826a83d307a40f392b48f4b01ac3df88610112022c21d83410f494ade3e089eea16342c4471525180d6150c928482b902a20aa91fd23f1c6d4ad611c88ad915a1752959c55b08354ac623d8666a55f0a1c59f48ad915a2042956c64f083942662839098a557154c954c1a71c6d4a9e94884c4a287450c3de4ecda1de29fc316827d106a02a42a080051d9a06320b7d0ef14fe18b413e8835015602a40b7800504dd4a9623191030add46a62f291a8a547473c950c7050c35473e33686670e56473a94fc2510585463e13a81e5231d4a763d587c8a537178c87852998342029a90ec4b724394a5e14380caa52b450c43c52938fb6220a464c0f10a924452406c80d11914a463e18882a51f00543d3c7a70fb93dd613a8f7492b309d44ac41ff83ca07fa946c86310f94a2e01c92898cae42fc0545287910a02a2942c549106945ce07891729437103c50d52838096206488052818046026293fc55303c149f606d9154a4f713f436752798c721a5a93bc85313dd49d63ed88768da300fc24f844d15ee1b4420e49c383a2270a4b1c05912c549ce8bc817ea4e303448aa43738e5e0dca937c5c711a143de87b81fea4db0f34412526b84660af2934c5c721e1499e24e91bca4cb1f0c0455263962249860ea80c6a4bf16f4367525d8aa2153c2ee525b80aa122c8ae52598aa2120292bc04b0ba2107a92ac06d093e02ea929c51d088527be01f841b13de0222928c5470a8a00fc2268439011204d492849ef89de27ba928c41b083a10e421d84f50b722222927c9c907c6288a926cb4b1125286e2588a1aa49718b413551ef831a47bc0c4524980ea2382923c07510a14916863924385222cfa920c07b11c3103c47043e18e6a0f843b7523f87be063291ec6a7232701248c9523b81b602ca91cc5570aaa177290ec1d10aa6031c065848100460a7490e818e8bbb17742f686ce95cf03445735237a15e430459f523591a61f62919c2290bd607ba531c35d0319170e11485c303dd091e03780d51622091c5315231837638da531c16114c52ae61258ab8a45f059c0af8330a45b12844184b11818e2c44064522b86960bfa914c3dd06e1489e20b8aa68127058c03780d501254896066922383aa075c1984b1187c62c42910c05100de035486c521f81f2063290ec73706e1486e3df8a7f1bc54866214842b0bb245ba90bc2d7040520f6198871b0c45081610280348b4f17ac2d346b1907a1ac290ac31703b9277e0b289dea42710ec21e849b0a1d4846319826aa41f01dc03c8330a3db12248f64ac3839e2b0a3d2c21b0f4a238a906c6ed0e3644ca905c96d0b51482602e848922b9481e12e80e8a40b05845755203804a0842900c1e5040547fe50990e8a3fb05940ae8330a3f7016c89951df881e477a757c04f1d5d47e603f8330a3ef145427651f58176432405351f38c4e19dc32b51f18c7243a605190e8a3df0f7c46d51ed8bde43c28f5c0650111474e8e980a6a3d3011457751e78b5e15ba8f2c6070c39478e24691e180ae02da8efc6391631477627c904ea3b7182c22351a1880a468233cc1c10cf146562449194a3b3128c0e080bea3af048c37c8124a3ab02a48e9c4f90839474631e91cf8c761b3a8e6c123024a1be489951cb81e2064c38a51c988760a1c2f98694a38f1cf42b751c584ea42be31981e5215d470e2e3841ca38320d445051bf881a122424051bd8c6620d28ddc2330115) (q (ReplayFast.packedGroup 6 0x1102a02c4070a86126c41853978b8e109a8bdc05d22f54d7e06f910ca62f1224939530f8a8615d2939c5e3085549962b8849522064d7a8c2c4ef21ef12242f18426a0f71cb43ab5053891246127e9c05308513e8687b841c9d971fa474cd19302a53a3e226930e9657062c0c780f903712c9e25180ba963f015405b4aa5a4ca2172546c54324592a0e24190ce944f01bc06a92f88d3301bc513931727851a4e34c84730d2528ee24680b6942f0d7c3199272934b16b49938893272d24d607c81868dc3146c2d0468f8ee624141ed83be8d171a2c347848082771b841c1813a88ff273454641598b060562236c21d0cee237a09dc1fb05c100b61f182ae805700ac0168b27027611b4595413b805604ec23f834f07b60ffc015813b08fe0adc49a447f805600b45938aa50f262c7a236c779163d00ae0158a1687571f34054402b88fe11b433380a3013e00ac00c940520a6084c1078e8f1dda3f4c13c8ff520f60bcc7d08193126a269415983ab1476098c5414e8f8056006410980a3013e09f413d8ecb1d320bcc7479407164e0edc0cb89a4a80f194458f540584ea09dc7765053813e414c13e8ebea807021411f5401843208e29ffc34727fb1bcc89953fb84ee3aa29fcc27d1fc11ebe31681e50f5e195a9fbc24f041d4fd677682771d7d4fce3918364a76f0f943b943f38f260fca55ec3dd0d2d0c3e1878de29193011c4644269a2124314136826908c22af2969c04525a613e492b47658a924edc2ff80aa8e4b1c943b2521b8072019490d808aa7e30d2437b820706014fbe1ec83faa1971f1486387cd0f62432a9f6c34d05fd472624f91c8908706641af80ad0742210c3e553eba32e378a006c00d01794fa613e80aca7cf215c4364931926624c401a531787c64c5a9e0c0dd27810bf602782fc914f1f6c45353e58b5616929f1c60b0fc94f861b382a881e703cc099817aa7bf0b9c12a820aa7bb21e49d7534389464d0a94bc54906be05fc0079296a79301ac22793c8a7b712cc03d88ff088606ec285858ca7934f2447553b180f622049d888d308c219fa9ecc4af22314f5e03a8096a48b491443c53d589662c427c8c35f0c663e42460c8c10ae54f4e1508762a7a3058c04d52f985424be2839ced304f241ca526c01714994f3e24e938ca79b129c03a8444a1af09d48e290d721254f2e24c8065098e4f26948808aa78f010c9e2c27501514f0e03784d8a783013485e53bf8a1619fc2f984408ff71f4c53f862888bf1174008845f02fe0d7c3fd93bd8f6209ba0bfc35f033a05fa9ddc2f304154ee60d489c2a76f066c0bd53b5a20a02aa467c0c7019206ec14388cea7674c0c31453b18966220443c88d310ea163c2c581bb0a16033422482870be61a129d7c5ad092a1322958c46925614eb63a6862712e54eae24b919312724b221e7c2c9079e20da9d4c4970d3e13224fac0a30aae0dac4fa53a7893e4e429d2c48509a54e8e2418a76915f125c26346318c4e18c445753a18bca123487851c980da431c42f91c901794e7e107820d03da0bd4367539d8c5a09ec1af846310661fe43d8817f001e18aa880c04b2202216c3d888c70ba2079413b862d21f218ac32d82d706ba1cf41e0539b891a02d29ccc48701be22da9c1c5b526b1454602680dd094e45449c153978a862b5294bd0c5221205f413481bb252d4e560478656a49f00fc228841a9447288c9279316a727011420d539190be431c036930f0176142c992538f80ca4c040fb899ea5734ae446f538d80d610ea9c5c41b271322642b7538790b6231c32a53858bca19929c1c48701ba13428b4c57322d222729c0c0ff09d94dfe99080aca6fb4294198937b87ee0aea936c3f7049a0b0a183d26d04dd056609c871082a3056418381508163121c058536d80724db28edc07f23b547e603e91f8a3f7049c07c86ed069a47ec0925379891610a29bbc041014e221499c537587ce063a9b9c96b0f892a860e8818e8a6b1d8433f413f8a7e14d409f8aa10c460c5c048816887f30adc1fc537188a2019424c87c50f92431c3e080bd0176022c9a7813307a608641a082aca6df0164217536d80ca1264953d2a701114dae035844d01114da6128820ca6cf00bc00e81289553016c5548212a6cb08e4479c8f30e254d8e28c8534a6c30f649ae535f90fe1312443c887014d2c662078b188fa3019424c8af70fa24d3a896c07b0966110a5fac4b122592fce5f88bf3082e2fd29aec35107f527d64fa818c81630134058535b88a213129acc4a909a14d5e02d8129005e08429aac49f261d4d4e24c84c4a687070457b514384fe02b2619c6f10ea530c62cc83e70ee52f465b984c116dd0e4e1c98397071231aa1c2cc3106fe2f341bd8bd086ff30c41bf8385186531060329143011530f60788041268605fa61cc07b088930c65e78c31071e30f2427c84f189230e41bd8c40909f213c61e83871865213e1c083911861209e413884ea6a300fc591934f88a200fc044534d808a02a29a5c49901794d2624c895580ca255405e496ba18a431c251896aa68f29fc43d84c6a3a701148e95345828600d29a1c7f90f9602b29a0c499017d4cfe036849f01812f665ed8bd9267b19345ef533b808a1b6420d53398926131a99bc47b08e24cd638487070d214cce032808aa66301f4222532f80b6048a3d6c4050f59) (ReplayFast.packedGroup 6 0x44ca2ffc70b028e0cc2186c1690a7d0c2e1dd818107850c1638492a0812b0c2c04a8305061a1aa435782c90c8a2f240f885e504a2199415e829d11b62dac5b38b85115a1ea2185c09510260b1418585ff012a0b145be82bd057e031412483f500ee33449be4b7d812a204c162830b16f917fe1628b7d057a0afc1fa8cd1214a17fc0e58d4096fb0a1c5be48138bca4a7c128866507660832185c2a1097218e499a92f90d2e0af4065814507ce429204ac095059a0b2c02284050616358466c827901521f343e287b10f46512ca2a881286170c2c5e485e504a2199410683b305752f2604a82cd05920b2c022840519b2354413a80a90f9a1f143d887a328b209bc409c06b1b1e18946b883ef8c0e2c12185c379050e0a7415080c3056a0acc5be81f10bca4ac4332820d16760edc1d6818b0616066c6a0430b860a0c3418582c917d62fbc5e48be904721e1c40983ee96fb0b2416580451aa2363c3198275287209c2584c4a11611091e1fb82c2812b335404a8d1d19aa347c12384730cd2035416482c704ba458415e82c3053a4ffc46d8b7c99ab347c66a8d3a9a9f107449c940c9a77025468a4cd581aa0b24165804504ba353c15e86690cca0a1c31285e519a9347e04a84651a76091c68ecd1f008a069405387cd108a02548738d1d05920b1c2f286650e7a09e41d050e7808a029c3e6884505920b1c13f90e707424eb62e38a3f8e7a1992123ca3f0bfe0b24165804500de035412380c90c660a1c13887b10f9a02a413c8d60a6a30bcc1064d3b812a34ec332825d1a9e035468a4d4f85920b1c16183a907662df269dc5c7012a119416482cb008a17948ee85ff1a2a01bc06a80c9050e091c3198cd584e21ec43e680a904ea3542123c0d500de031c51382c519aa34ec1238d4e9f43012c7d0484384f2210a7c8c19d1f214b5e14293ac8cdb0ce4336518f8086463a8bac4a325ad44de01f91748ecb012489b468f924a1a3a1c9c19b0ec90dfe1c9837ea5db11449a847eb80ea1faa33cc54b0cf130f60c98c3c8dfb0d1437e52c9892a4bb2747c49725911c4e24f8e8e82ff15240bf445f8026117a36ac6d50e254d8e2da936288fb0c8423e52e7868e4b9a07ac2cd01e9413e024904ea8c31234059545f89063d5a98ec0e115051c9624f931c87a30f4439252db890e4b6a8fbc54f23ed2b9e25c8ae695c72b8c20e545d896e075c1f280cca787035c9e153ff87664ffa9bcc05926f14dbe245936ea5c71bcc97145db8c7e176aa2dc4730cd1516616482cb28af18cc1375451a8a2131a219c43304195156319944aa8a701d486c5451927210729dec7cd0c664ef2a27c4a72531513630e86230fd6183a873c04504fe439c054544b85920b2c13c826ea8930f5c9ae543f827a0782961c4a9283d4a7625393a4a53303849d25277868e0ffa903c7b10c55439e3e6880b287d360612b809a9a6322fc32d48058a861632100c0e121cd02566c085431a6220140b19207009e080404a80e11ab108061008d8f094a011420282cd0596018c3d5863310d936066c088052492011420282cd05964a643d587d524ed4a660368d70a4ef080456c8d8ea40f481c698ca3f1a4d34be33980bc900b08046c78045080a0b341658cd900ca1eac3ea8ae08f67058c04e420184021ecc402482381c24392402d2471ae11ece2ff8a3f1a62011420282cd059601b424f87ab253a1f540c881a5167e4b0c14381bb1a8212ac6938d611c6e24d423d87390aa60d9c3b886968403011420282cd05960804036849f0f461eac94e87c50faa02a459f88230596101416687a310a61ecc20d856304ca21da100cd711a62214493b8a3f0956011420282cd058a0b2c011801700c61e8c94e8805032208048fc8bf50c0e252c23584cf0a4214a40928d2686ab059494c420185960b1c303871b0c3218842e3823306aa09541a48201024634ba93bc70b17e9436602890d8a2db1ef493b4d319af251248b68a3f240e491c69852079af251248b6920700ea35c2a24c499008a101416682cb00da112c3d1929d10a621e420d85690989481e8b6804f014a02e40b18eaf240e02528b6cd790932011420282cd059651243d1929d10a621e466c924f0ad24d6a2ffc19b25fa17fc8b6544980ca33628b6c2cd059245b294ec2cd0596011494e92fa9297252c34853f780a24fdaa23c8530839511616682c70082068408a544384ba0aea51fc045059a0b1c31484f7147d4eee02d93baa3bb01148ee8628a88316cc264543f85960b1c0218202947f068451f87c88a1b1014286515d80ba4572441c499080a0b34165806508a200fc26387b3110550f627b9256a877122c45b54398f620eaaa1bc06b269d50d6249844f27191a6606b8698a867150c991489d913a1f3c31450d981c24362a18c5f3214e168227cc4f9212550be9178098a85b014c87249fd89de27f2a15c4a7088550a62578480a84f112c87f40b181ba02c2a12c8091039508e2629421a21621eaa0fc48509a9507685282c2a81b1254a06541b8a322fd299ed33d17b5279620889e4a83316d429b54178956133a5dbc10f176d50560d380f913dd504e2b986252315504606892f8a72b069c4e15119a72a23aa7abc4a709a5168e257851922323d5c2d1540f892e1a7c263540d8b5a1312935c28724d5502e2f593a2a813148422154078a42))) (q (ReplayFast.packedGroup 6 0x54ce1a38330a68f54cc7f8825920de27247f888e91faa2724a998ff104b201bc4f481631fe63d8424b827d268e424aa99c9c91fe23faca7480450f8f4ce43e3887aaa63171c3d650d380a2434aa97c71b0a7954b60c98f6c8ecb15243b2531b80f612cc2228763045a4c6aa95c4a1155154a68c9922d10a5549e38d8620aa4b141417c8128aa331a3430d5309aa324c248a755238c4e1a02a61c69f29852e4627b8b90aa434bdc429506f8d461a7c837551fa3262264a8c46fd82661bf2a8ec50b03762012a8dc87d257954662a484f7032e15c2a8bd22d10f1545643d940caa270ba41ad5511a346214a265c5b30995543e3a6819d0ae55436471881b90363a62a85d2411dcd542644887f11d3118c60358630aa0f284c4a54631807e18c4045550589661112388c71b066118c60df843b286e04d4388462f8c5e18c2a10c4950a865084a0652d1892a4b42a81c40522154e762a4939caa031c1429e49c993923fb2a7fc41d2223444432d54fd8c4e2a32a7dc259203d53e6202885f24a220c2a7bc5ab0b4153d6017932ea9e7189c24e8830a9c3189c24e8834911313d42788888a9770f6c3b954ad8112022c0a6823326ad288e27e94e0939327245118e9d295a52ec24b849320c201ec24a88e120d553b634f86270ba209dc57154bb9fe252b420294bb1fde3fcc34f862729d716b4a4e84c2a9773fcc34f84c7080a21ec43c86a725ee464ca7554ad9c323fc4a76825929763fbca56935b0b623fd2a78c2870d2553b6a0d94eca52f067494b54ed9fe23fac24994ed10f653bca7484c2a9df16cc7fa54ed880a1a9c88591930a9253ae7b093951f4953a63518ff4a62b4c5442c54e78a2a1b3a1bac73706e946b60358493007e21ec43c887d0d4e217c3e0924f083a4e348d6808aa9cb238481254e38b6640aaa70c0fb23ed1c4638889f911c5537e0c88126879f0f3c44854dd89de4d5aa6dd3951c11536602b8acaa9af01ec24b849511c239a2a6ac6270cb1534e3b3873aa99f533c10854d1906a158432c54cd80ae5332a67c02f025553360d682f3299704ac0178212a98f04143d1521f834e487a854d4b90ec530e62598c38915742a446f8457115527264e48feca5074a0c6d6469b8ebe1a6aa41c161290527a602889e89393288c74e8ff11392531c7ea52f78a924c9a4e4c04d019e43fc02585d110b61ec497b8ff30d3e189c5718281015e02cc7f38465035606b44e48fa51ec206ec3f952f7a9724bdaa63d4c71d3953262e88fa0934b150c4d254c784ae287aa62c54921a9530e2e88daaa983078c92554bfa1de492aa5ec0fd006952ee249849520bd2b2e0d680ae8e431c84565425384a6090c19854b9850e36b2a5bca130d2d4ab60058001255a09aaa53c1a90319520e176932e82b7056c07b814a9b9307447534dad8c5a09dc89a4dab8c4e2b8a684c549033a4e7220cc4ef0831338e0288253294d337e017820a9447288c66f8cfd19c6339c2268dc499c711442258ce299fb12cca414cdf944636bc385870900de111c2258daa99ab12dc0e88cd5031d288e5118dad08a2112c66f86cb0d761054050806f19fa34246e480cf009a287c4be82571b4a17c42e8893699fb01bc050840f12fa013467e480d901a196aa5ac00f02291f9656186090fc9288e5118feca9670a940eb8b32a963092c30486208fcb2b0c06187e4a7cb4c9c43c4215848a0852341c62710f623349d493e50d0552be07e818ea7cb1d7c9f254ad90f61014316931e9447288ca55c44b1fd552a630487e49447288c7f654a785da082aa52c8c70cb50d961b2883b0fb9528e07c81a7024952860d6812aa93f03e40d4932e9027154c4094a239446114470c531b91fe4c6c3b14a238966288c74e549da63e21ea511c06f019e0134511549b834e24d2629cc550a42314a1f7c63907dd52660cf8f68a92f0a7406583d9057d08260d0819b1ea508161048204a92b083451782c2a367006c8d95493849a0bb410651bb80c646ec5264a89a542063407f91d0939b02944e68a88a92306e440981b4a91f4414056526180ee4982a46c2751b4d522e2a4819b0ae552260e88b330046063aa43c46908f619a2a42c0791621520e384870b00f61122a40c1a503423d8aa3fc1a520014c1627b930523254ef6022819906be4ef4056503d84ea09e481e4e138a92150c70947f3a3261fcc8a74e6b8b5a16cc7354cd7859e04ac66b547d9fc61a847f2547b9bfe13e627c9192a8f30114a3bd287098d51d62d98e28a8e7389c3508e28a8e3464c7b3546f892e124c80b546d88a2112c70f5189808a101486a826b0ac64622a35c5990b3a14e20eac07703aa146c07b815d029551a62d685b3204d519e2d69024a8cb1c24224521183ca4842a2dc46528b5518e24e81be9ef709d47bd4aa98a9620c2046c2f3155208340a68233011948b62a1863324590b9e12682e6a8ab15242a18fcaa89701bc06a804f21c950e62b9857708b2105c262537d859e0b441e052a185aa0b440c651af83363e8a873c0c703962c4269dc4d70a66026a68fc44b098d3476225933899b31d7c2c74cd58046031a668c1a924612fbe07c81a900b60bcc0954beb8aae46ba49cc93909952f2643d93ae812b356404a8d3a96fb02940724b67a606029a456c01f0066082a173c2e70419204e07c818e8d5f0f5446d46a98dee) (q (ReplayFast.packedGroup 6 0x217c3e24069801601a412884f280d3002c7328069202209f429a85f905421eb42e3812f149a2cca39fc363066104be337827d0e7e3da409781bb0542079c6bd8d7f05ce0af452687e524463eb45a1901a8e7f19bc13e83f1025f3fec0dd804501521f343e287a50f62431424d812f203607447d645f98a6a07c40058069202209f480f806b1afa35e402284050f5a4cec05485cd0b921f343e287c9118e217ca7987c1279e137c56780890bf20d0411c9021101e535439f88dc8a6b002c279c8e91fb901a60058e6529f601a425084f280d3011413e80a90f9a234c034902089e7490480d40698c4e01ec34e92412a0a406c2f985348017002c034827d1c3e01148cf86a31c510fc6a98935086c323a470b40699cca002c12c91ad1c4d019e13e953e8017002c022827d015229fc43d87cd0f6254fc83187c5267613bc97485c711d239947ed901704a20a8425c81e706c2019c52680cc80cf0114a9f80a920c63d9c4748fdb202e18b41508d771ae635d46b887c910ae1f1486287cd108a1ec499d92e9017206ec2798ff9033e04bc7d581d11586404c199959d0d4619340339563029e043403492ad07e20e8a279cf671aee35cc2e382e7041a0aec56183b1145e3eac0c9933c86c312e41508d771ae6431402d93511ff20d840668023004a01dc4ef821106620be41b1940d20250d8e3b58a23296d0d866bb8d73037604bc1b08faa83cf01e4a54412f8332079a005ce6504fa0114a9f88e92b5a096467e8251001628040dd807b27c6011405487c5218a1f343d892e90b8e54fc6c8812f20020d8c7b7819f03ce3ecc311871b15850d8e022953f200236440dd8cfd01521f1486287cd0f624cec277947f03ce3ecc1b0cac301f2277a0f3c35f0c56003c0bc412f9b2206ec1288cfd05ce4d445618f6f1f662d0c92090248017011405487c90f821f343d892e90b9217342e3933b2a7e23a4143829905420a746c78d930c5a492c136800b03ce022c9a783410472203c097900106c213c446e412f9b2636446c782e726a20cc47b7812f09e623dc1b188dcab5b09647f155ab87b60d4c1fd4e65814a039413e8b6e9cbb397484a844d1cc9397622584511cb956a62a0818eab4f48b40d29186a35b09f434f91acab4b1d14a6a536586864d92ad1d52311a62204a0755a18ac6106aacfc5d129fd567624a9478ab3716c42614e419c82424aaccc4a3106156062509580ab2f1d0ca6a559584a2564e303885109622fd48f286210a2e17a438d8a13129647e2ac8c62d1f7d25ce3138f4712e63beaac7c0a909321a8c53f887b2881563642c875d022d562e2f8861eab131bdc91555878b661d0c9d4808f2af1118e23191030ae945e62a591792395561603a8446ab07293447053df91c24f6400b807d00fe1c2410593df059e0cc2ac0c7430c4e10142d78543151a4a9445f84172af155fe3628752a67f0a1c99f5127a24e464aabec2d9014d55ee2d9951eaaf3189c34e8654aaef1c1c34953e5a7ca503aa7ac2f329e955d61d6818ca71f1a9c43c887d083a431c3e0938eaae71efc3e9930089971a8c265557188e211a426954f5a9ea4eeaab3c0452acd25ce34e8972aadf1a743138972aadb1a8cab04ef991c23be24b9c745033e25caab5c4f91df5558e022819f015a1f2442b841b0f821f3442287c5080a558c03354d58d3a5352ab4c19f0159559e24f87a4aacb270454291eaaac747a40a7810d0742079c1d183c711ed47562e391d4aac31264a3b528b8c4e4a2aaa6c8d910dd0b6625280650f8a1f2486387c1017602f4aa68088822347e44704067833e011414280a90f921f8c3e087cd0f6218b4044800b0012019c03492ad04de04441e682d91049159642d885310ba231c41887cf0cb61594056555f8c4e1a7c32c555d8c4e1a7c32b46878ebe1a1aaadc4a52ab30a4447cc8f90151555e5f5818e9f7f128c7df52ffa5fe131a96bc1a525ad55560dd8b14aaa7553c3778622aaa317a4379820caa9f188c31085bd0be1553609983d3052623da831c04520c5552e24d87a4aa93174432d426986be066413491868d0f17cc343554782ca141429f554580f6110aaa1c6ff0e0219fa34cc04f0d31527e179949eaa831c5c17c85050df54a2634f8627251136ae34f8daaa9bb011420e93930b8e5372a9fc69f092e51daa9ed01d0ba23f72a9dc35f04d152262a99488aa732a343e2553782c627a22bec57d1fd94c3627b8543261954d61ea83a911b53e6e27c8f9aa9af14fc27e851ea98f1c6c1ad54ab83421d0c4b95339889a2b3a8f4d4c70111277e02d89de9c87126c5544e418f92215c8274e3f9586280271cc41303da00d24e4c2cf025115f64e48045080a390c228844b23d238e471f807b0966111447082590be638f472094d704fa189c34f80a90f9a1f1453f88d3264e21ec33f857d099147a64e49535295610147f8953723d229fc43d87cd11a61f1424a84b300de11142f98ff30d3e4ce2a9bd2491fdd54d612c94aba956390a99cc627264e4ce49d45523892e548a9a3d24928cd4ce62be867ea50f180431051ad892e51e28cfd287267141be43d887d233e46b2721d3471392390c7f8906f13924d1c05280ed1729390ea9a8ff104b209f43518e42a0c7124c3d24e43a0c60114054866f09261e94721553584b23fc413e8045015229fc43d93391fd5) (ReplayFast.packedGroup 6 0xf4c099834102a61fa442682751b3d3ede04a8499008a3edc0c880a7243629fc0fb8d9f2ae53ede2e392b1012a09d40328499008a367cab98a7f0d4e029c97e841b1f6e15a49888e36a9e3024c81dc27520753c8613a8f2096fb2df417981f101260114128820d0b8e179420e885310ba431c3e18c2f1b16389480e8d8709324c02617c0931e312df66178b7d240a011420e885710fa21743e18853218e53c4a7dc2751fb953c6022849926a651d4a24d33324d6299aa0cc0652666126493580bc985f4814a0c944903ee486c02280a714fe21ec7148c2f1c41512602280a714fe21ec7ee8c2f1fc9506690285c725724ac413a81911fba3f948d78e17093216cc71b806526234d4c0dd9294a57309d40498fe0a40b09d47854c2f8b664d4a616c28704660aea614c6a72b4220d24e4c4a50a9607049884973985a30bc3c38c288f4b013c04b92050135024e21e800b04ba024c070809b057a5124161409380161e9491080930016097421e8045257227247fd8285015a1f143e4885f10ae10742e38973248e53c4ab5497381264ae421e8ffb050a18b44b992e91f354ae695c9418a9e340443928f458be618724b9c045087a024c7fd828512e63d12a6ac1d311c951ee2f994f0a573002c95c827d0126491c337804501521eb499d87c514fe431c42f887b28f655b49a9901929331c949aa9255167e087446f89f993f20562a3dd2471de23c4c0cf92ad26ed4ae613e843d008a3c3cab690029177208c997809b100701cc2a6c5331539024e00587a5012651ec13e800b04ba5264a6a866f0a9a4f422e4c3db0d2d15360058045080a038405487ad267635f46bc8f150f9a1f143e785cd0b92127c036862d11f21ec4863885f10ee10e421d828d2572495426f8587116a22ec09c88cb100615340e454d5a8f6002c12e94d506c2407aa6ac00b04ba51ec13e862727a203849748f14a93351ec00587a500a20974a4c9247202235cc6bb80e1104612ac867809b00e601c42358161296f0cc414d869705821dac3b48b36a933002c3d2947b04fa0974a4c836120215266a298f15203e189c974547b80161e94049800b2832491c3d2827d04ba011405487ad0f8a171c42f861d0be651ecab68725203151ee02280a90f8a217c78984930876018ca9b541984fa0114a9f8f1b2ada40b29f1c41d0836171c27791a68f4b4f8c00587a501aa09f412e843d008a506404d947b21fe21743e79481015951ee0058d531aae3f749e18299053a48baa0cd3e300161e94513827d087a0114a0c90ff0ba221746d587cf200255a47b75419a7c6002c3d28a2704fa10f40228fd71fc63d7cab78fe4a7c7002ca2587a4a69f01d475749c9a9323fea1b0c0e127a10a6e14d836091ef0b544e4443d801623dc910800b04ba23dc06a8a2704fa1914022841511d23f8ca9f843d1fb923de3d2827d269e54c400588f700160144127820f03d6078c52691ad04fa011405487cd0f62492c14394191afe4f8aa0cc00b049e014410781eb149a46b413e80452ada36749f1c2bb07ea50ba9a7c00b0f4a23dc78a827d255a31328fdc1a91c6d1e9600591fb01c209f4322841504ba10f626b809b0f4a10f299ec3f515d54cbe38487050c4110f63d6843d17294ba6022955aa55b1a8c78e51fb84fa01144748f0b1fba55b47f251ad859e0b4c1055063896e07440634e658e8615da47bc24f00a203841008823058649b426b809b041601cc03883f5059e0cc429987090c411e9629995528b2f03843d943f1a7760094a9b4361853e0cc2046c07707b21e92005c3610016023402288f701b2094413e862d28f6165c1f88e1f1c36069405681190f8a50147114c0187ce167a5a1cb3f0cee1c9247bc27d06c2094404680451be223dc05687cd0f8a1f24463885f10ae10742e3947b26a2386c30e8b431c5256947134b438be6181c3928e1e91ef02341b0825128f606941f88e1a9087429415e4361811a0d8241ecff9280a3ff23f2d26d292e0cc23d2c3050f49170620985c10901165e256954511fe051c26b85970a421d8c14e81dd00f633f420780a100b603e44ef82268e7f0fdc16044f3a14a20f208cc5b509ad023639f827d0f5a002c128811901b2023427947a58bf20842279c5c716ea52543268b78811b002c08c80d904fa1cfc3d685c7008a02a43e487c1267613bc0468645172a1d6421ec64d172d046639f800b04fa094402280a90f8a1eb42e3861d023213e42f9885f218e3bc457087251ede181c7b3411984a21eb42e3861d0be6188c02280a90f96440c3e487c10f8a217c3e68845118e4cec2778645011a046421e80652aca1c94a56814d1ff2406416b87451086448c7d591fb03221d644f083a320261e742da8ca8887b1f243e087c510be0114789806b279e10f404484f30a160534a0c8f16823302a43e591030f921f043e290c70f9a211446386450c0e1e9403294ad05ae2b84800874d205a1d64a3f912310860e8c1d0879d180227842b98fb30f0e0d746548119204a15040c7859919751e967878f1b0e9a535478e473f84fa002c39f80d916dd1cfe022827d01521eb42e387c90f821f1486388e91e162b840328fe32ace267c7ed823323c917e6167953280d301149a882f32776171c017841d265e21740a687c323d5002e034800b1c4114d617b82e90e7d13ce022954a825f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d447af8251041a0c141db83ad1512082405387c5218e2b847b74f7584f23dd295ac06923423bc2184c3092ac13ede13c8fb6a0df067c70d4f7b84a20834517831105fd0c268d083089a6f09442f2949527090c4615d83192af90c268378bd300d2029407283091c0638c469b83109e4309e47b143099bfe126404a8093008a3c8420e841b0dbe0c247add3531b3f16cc7b84d37893e12942518f6f1f26506c7cb43119a6e0254188819103363d6c7bd86ab84a2558a188c0451b3d0c26022887d271e1f043558309062209d495a9332aac717949c2820d23664ac4aba538f808a4e3c43d506f80d23bc2317c49326b6124c022887b10f221f453f86a70f824594837841d083653e436f84f10c5d475629986229c6309e47fd4bd380d246840498f6c941b066c4b540f5894e133a034ca0d01ea01a4ab74a0d81ea55a403480452ac656948ea9567090a45fc50784cf141a16ac5e94a0d808a02a43e591030f9a1ec43e2933b090a133c2d586650cce43c4506873d0e5a18943ab86e72b5a188c2b982510a8638c25e9c04501521f2c88187c526761994333873d0c4a56b45e985730352384aad6c4050ac656647114e319c62471473455a581ea558cab48069008a27043e4933b0f82215c2779333083a08cc2e383052b4a188c30e8717090a45fc33390f1099e18ec293860f064203eaad2c04500d255a44e087c910ae10742e380f50f824ccc1198305267613bcab2814d090a129c26786230a4e1c5c221801711ee03eaacec0452666127c3898703055955f618b82ae855b0d040328a670176086415655738dce1d5a95cd0030b623ff207dd1cf01f64ae2ab4c0f500d255a4ab7c04501524cec3e484ef10ae10742e3956f04ba013c0b18eaf0c46008c012812927ee4832ab7d33b09de011405487c910ae10742e3825d0cca013c0b18eaf004604a41db8124aadb19943a891ceaad303d40349563008a02a4ab39568aad706947875569808a1f2442b841d0b8e1f1424290f1080a3c6c9168f16aacf12a42da92d8a91f01140d2948f2621558e0349561814a03945b7555ba81a3c5aaa9c5b7172553763f88152a6231d1c4f04f4b8b623c72617c29b0d290d8624b8f4a81eb01a407a8c2f04ba0d8404992e9202a4074357c04501521f2442b841d14fe21ec3e2885f218e4cecab086af26a54ba612e934ea40b431c42f86ae9e8718cc9744c2f81ea01a412e836101263d0c617825d008a02a43e287c910be215c20e85c71d5e187403180750be610ec79e4c2f892e124c7a792471e7903d69028069185e4c441288093008a55944e0814d0f92215ca6e82f300b60114ab2814d267613bc20289c10f8a01940f887c90f824ccc42b841d06821b7c0f487a301de049409884e102060294aa980f502d606d2aa9c04513821f243e0933310ae1074ab2834126761b7c0f488150472086486553e3938201149b8520580d230bc90293118126389290dc96b1c2948160818093008a55944e087c50f92431c3e08857266610742e39204930716d42538982a40b361c1a0823300ca3f846c59205046a02f405d82ad82660f4c15651a982621e9a4aac7470aed01a613c806885b355443ab4265a66a52da034c26500d20b640708d671ac6097415e82c307ae1e9216cc06905b2094497e42d980d2099404980451c363c3c7ff8d611aca12144aa819123a6486c05385c703ee0b64878900092ab099404980691ffe12147878d651ac2011497e81f10bca43c480084a505222554ab9814d0d4e4f8a100c22d0c3501a6132806901c2013c12e820110460b0c99793bb07ea0fdc5758c2984ea354a034c26500d212148d48c292aa609449885553890a53c4988d31123a5552e13a8e16a62302542e390f104ea011470b8d552afa3f8a614c069090a46a4988825118514c460348485235253c4614d1af04ea028c04a80451c2e355461485c7083a214c35390c72ae62b8424f84a31fc63f6c7ef86390aa62c62614cd55012a011420290f10cce3f8c31284a5185255ca8d7c275235d01a68d4809300d20644712921b23a608cc2e381f726a23f82034c09300d20944a9852c583363ec2034d1a9012638940349530a40b127c252901523ca40a28d4c0931e3246a41289204a5734ac496251a9a9e248125bec163293d09968d4826516f91abe5a1949884cb01141328ffb2a961abc0538a7f10f64c42357c25d093201140c889cd257203e47578063017602f40dd82871c6e061c15d86af290d552e0498ffe84cb09740498265203a53c4a7d43f189b64ac2132c25d008a0fc4a788265014e29fc43d93532a6716cc13a8fe484cb097424c8045080a4ae4a99887b26a615a42af841b10a60994418553384ba1014353841b0ac620d4132c265017a018c75752b98fa6431c3538879083615a49a943f184ba0fc495c553184ea3f82a82c5e5149a54daa78c5e526a146a68d48b7c927324e420e51a99e1e024c902825d26a2179478c4d9fa3a6029c90d8a7f03ee55ca5becb7d1ff6024c02280a51b3e07c41288f0f01ca3ffc70d8d611aca1264ab982bd1e4229fc143841b014e4d242778191029a46a2988d3530b66400a97ec2751fad3c86429885d218e1f0ca244d9f96fa3fec79094f11b3e3ede13a8e2a9b3f025424c8103008a01947db841d25da214c42e90c70f86299c05d93330432) (q (ReplayFast.packedGroup 6 0x1f1453f885f10f64e34a3184c5281a19c428585ab201220c425b85410a9255d42d04fcd9b7613e22b2c0c51c3913e62b2900709f2034489b805515963feca30849d080e18cc13993fd26523f329fec633093a101c9ca80f9034e427488b854308d221dc0c68821289544de871844d01a2101c337901d1ed2123427b919303ca02cc89b8853002e03c4ab79302a79f03c41af87ab103a4f528f9c2732b4113e6803856509f2438c8f98ea4a65315241af887710424f52935c35d03a252444e148898c6601ac226849d080e1f143e4885f245a20c43d18857271a518c2a3841b0bea04dc44451f3a03a35f404a804b080e19bca7d91f30322066c7d689c326064ca28f9c44d093a18cc9fe8861271a17d4a31806b0096101c056918f0f8a1f2409b922d1062215c2a388890835462604a8ffb089a12740d291430f8a217c9c687010f92215c3e0863329f113e680390e3089a3da475294fb09f1438e0628e209d7f154c0e881889d73079440587b103fa49ac9084cd783a2204a2b2d59d0aca3f7406c84ad2632335c226809301b219bc08c8ebf1d721a743a187611966249465a4cd7818a385a2b2d59d292a12749e791f3095a036498c827701b2101c0628565023237bc6f495970a8653cc45f4565895a03642e8804b0206189c24e8407018a07942b2925709de462414384d90196008c00b807921c64fa40c880e7024a335c0b28ac2a1c7189c20390e2ab4b03e4a5355a186be4f529e7d3cf2b39438e3e687c5118e438ca79559d880e3f6480380d9095a134c2438ea10506189c08c900f2012565c54688bea92b52549e780d9095a567422680932b424c6474d55a1889a024c25680d90ba243fc42d88c72632562c756559d895a03640628dff1c2e4c642e880c51bba0a0c72053cf818a388422693ceab171d0cabc5589801e09c28f9c44d21fe214c42f938d04ee43fc42d88c70ba247cc94154959fb2401c7b280d9095a525498c8ea0a92b189c203828321261f343e287b129e65014a4a8549201255d4065557d83564b6aa9ec34304714f3e32280c51c423f74a9e90ff10b6214c9418277118e217c8f993ceaaeb07447d440d5a00e4e6475040c581aa01bca1680c5143e35ba062c0c5014201bcaba840d00a625f2abaca1f1ad5450e0219142aadf418c7d6556984ee09f47595561940a07e450c5495850e4842a25c35d27ab0794a2b5261850a0a0c81b50bb84f209d481b4f7785b6080a062c25d018a035404d922f05320af25e8cbd11d12011c7594bd1808601047bb4a27811e55720ffc27703fd089e050829d044d287ea258a1f144e035403790e4944f289c5e880511d35343e25b9260944f289c50fc25d143d289e6878a2717a23aaa699c6a31ddd343e20a8d3304ba2f4475295690896035404d816702be07c4ab08415268e343c2e890bb050e09dc6d689db2ab942ee06a95690136057c0b3844b082a07c4ab093471a1e189c2e8869f17a21d8ca4a82772175343eab08bd100de035468793d51db555a65e895691d49530e02594c2aad355a4a76c04b29d955a65e895611d515596350869f1dd9558e02891acaac3035412e82bd053203145e8825d24764cbc04d8cf1245d55162a18ea6a997215c20f54959d1a112c745548d895a4e92a15c5ad1d4d206631991351032464a062c06f01aa0a7406283d905814ff6022840514fe1a9c41a95a101594f0e38585389cc70694731538f9b12363419852eb826a251a910c6a927fa1992531ca6328ad2f4606a825d0136512c9108bd125d60a6414e932f245e34a46a9827509f14bae06a825d05792f4620a8bd11a674f0c14c80d5095a4e949108a2704ba026c9a384d70a662a7429495449853003c1014bd181aa097404d944b244201bc0b3815f1a6633f42599545162214ac29486230b8e4bac6148bd116e94baea4692ea9a67035412e809b02be059ca259221144e4cbc15e8299053a48bc699948d089609d46d253478e0a1c2435986bf2b154c0e80d922d203d4ae695c8ffaa5fb4c0c054503b84fa40ea699d32f05320a7419886cb165e18742e38d3308964bae7208d349a673904699506fa0de37fa95ac2791c3505f6179817c984f46847b4417d80b6309a0bcc17902fa003c230826ea07709e481d4f9bab12082a126c24d04820cc27bac2791ffd3d6e0dd89829e4306947ff4c27883a106c2e384ef29952f4e1d3818e861301d4a15406997a60c2412e8069090a03847ab929921a2243626b809b057a45fc2eb8533165e1882034c30917a601a495a91a1008a243405487c910ae10742e387c510be09747ba861d0be61c947c992471e863e6a486d1a11ed2097448685e5270a08348d992b11e4201141db83ad031a08240538a7f10f63d6a486c045121a171c20e885710fa3d6a486c25d008a19947af8f710b664d4c43d86230d4e1c6c20e890d03f607dc6134f7b84f24bf27bac045015229fc43d86af26a63dc47b38e8f248e4d1a703c49325d52a26113822b06610c268d092b517a60c242428069008a2a2405487c910ae10742e38f751e8643c47034f75808a02a43e48857083a171c3e087c510be431c04a9565266656741198f431ede47947b34a8980d237fc95a8bd3061201a454485e504ea3d7a544cbd3090a01a433290f104ea2a247ba82512aa23dea544c4850cce43c433292b1008a) (ReplayFast.packedGroup 6 0xbcc02d806b159e0224119814d12064eea613c2510bd64d42432c7470ae520f602a8aca85f70944a78417d85e600fc20e841b02fa171c2778191295a2a1497d422784e618cc99440d5896e016ca49820f149a46cc0f582272449002e24e84070862031400580d101aa367c693883d1c4a37fc319848d016a443470e844b05f606ac8938e0885f7385c6ff866f1c360b6c13982fb28e630da41ecd2701aa002c0688407089e20f46968f6d1a52123431980b3016a005c7e68f6b263e21ec871483d801603546cf8d271f1a00f403580d1093a101c886883d2016123431981e5016602d400b886503563ea40788549221d2196068910d0c663fdc16d82732416418c8048eb9259120f606a800b1a4e113c068849d080e18cc41e8c2710ca51849cd80172326449c4298d431a8e48b47e68fae984f06ac9cd88a92a52408a432d1271f6120f631980d50016349c6cf8f8d089e034424e8407086221941398fff091a464c89380b310a620f47d34865801603546938d9f1f1a00f403580d1080e21940d980b5091a3ffc6138fb090cb18cc06a800b1a4e367c7c6844f01a210c443282db1ffe12348c980b310a620f600b90631079219606a800b1b3e349c2278f8d03ca43e42e3803d01a210c433780a11f3a12348bf80b3243a0bec75c8c370cca199c00b88650e56031ca1a92cb0cea30ea8e1c8532385498e350902a9f1b113c068849d080e3d7c7f08633091a02cc88680171fb23e348938fa29f1b418ca948fde9a4f367c06a800b01a203146938e1704ee443470e844b2985349e06a8d9f0016113c69394ed01a2443413b8f8ca4173fdc6138fa89a4f03447af8d27221a3f62693c44f01a2101c8c9885b10a6231c42f932725ee48b4a3185411f463f7c28584b71a4e22a27e6c4b71a1e418c08b9497214a091c0d94d9f80160344a1d911301aa101c6cf8f651eda112c7e68f5325ee21e4871ce8f1ee13f3606891131eda49c40d58f6304f61fc47b84d9f80160344a1d80d5018a367c70e844b275638a26cfc00b01a250ec88980d5089e367c8058f9da75640aa6cfc0d5089e002c068943b24e2101c6cf8f9d1fee06ac7d4900f25ee21e47474f9d84f63e363f8900e9b3f1a7c22780d1116e11a42329271080e464c9d5885b10a6215c463885f25ee21f4a3192d10a163ed4693c1ab1a4e3ff4695c74d04f6557a06ac0d5001603447ee8d7f221a13e2613c1e5279d035600580d12876444c05280c5184e171c69580d51c424074226919310b6231cac590209a57309c2e3800b01a250ec88980c51f1a380c7cc844d007e107442d88c72b163e72693c1ab03a2482c66a4c279ed2002c06888b708ca094452680c7037650ec05284070cde031406a8e21089a464c3f988531f5a074498141fd945e0aea005c00b03fa3a92448c5a50a4216a20fec00b018a07f471046e5a9961f220fec1fd0016113461342e78e86448a0fec00b200e002c6bd8d7f2ade40747b4827d21261f3446381fc85c70fdc19842dd84f63a7a08bc4b724c5002e0058e831122045a005c1170896002c06291a11bfd002e22580c500160b8c6938d2b0896367c317419381fe47da08bc193022e3a8467a8cf12ade3aa42f5805f085a13ec215846904a203146ee844f19ea33c4203940f0dca21ec43c827b24ce4bdc10791b31d3e551474881eb05ce4e7c911836b031d064e06281931c3a55d4712869f0c4e03146ff827d00824ff20c9c117032600e422782dd00ce3db216ec25105b921ce2f5862285bb068431488f10f8a1a7c42f900b286a17ac7a24193822e094469b85e5270a08348d9830525620b3c51782bb018655bc7b2900f0d4223c40c8819303123ea208bc11705ba3f7474d82e31ebd0b7608b841505ba35fc27c42dd85ba21cc08b4b879d06224622593ab1d5921ce22581e5018a37740358e830096101c7568e8f10f621e443e86a70f8247a492742dd822e0b74062954b018a112c025849d0acb19bca39947685bb09d416e42e38896468216ec06b0896012c24e8407267651e405488550d421f143e487c110ae10740f991e91ee1045e2b281171fba031470b8e9b089e12746ab8d5305ba55bc9fc42dd807219bca3e9476822f1594871811705ba09d417193fa85bb113c16e82e30bea3aa23f8ce8f011e565a372c44f0beb503c43d882d2b2e3ab2171ccf519e255ba16ec44f007a01ac24e840701522154a3b87c50f9229fc3e78233046e1a8442f87c10fc621eca1a9463011213142f987010bea19c409a887709c615ec2878891111e1fc447a815305c615742a3855b288a21cc16e8b870dc9045e87185651d4a53ec7528d7f1af63da484987cd118e045c89b901d03fb565c81041179d4a3da484987c90fc61f3440581a1086219bc0dc8fcd203a3da47fd82db007a43dc27782fb022e2f940f2808503f93f367528f6921261f3442287c50342101c31394f3151a152480d8fad03a23f32acec0f1231d512e06682b3018d0bee18186f705f5438e2b290e3018a512cabaccdb19ba55be24485e329f343dc27d8501239d5256331873d0aed0bee906830305f60d2430d86b70632183aa25c0c51bba031471280430c4e1a7c1418dff27fb52ac71451378912178c87b84fb2ad93f367fd81b90e9a0b6c978835d074115967ec85651f9a3a84227849d080e3d940d0862911e2))) (q (ReplayFast.packedGroup 6 0x9dc2e892831f4217c44298b85079a08d411b885f0f46209409b81be884b109447bc0d1221910960628cdb059e0b546788039084a005c031807b1ae6113c7ba8d290a0634ac47b4f75889e124c0d093771bc61f143e4885f0f8210ec4cf85f3046618742f18d891c171a8c6cc442599e210340628cdb01420c54169832305aa00d402e81691a5206846f187c50f92217c3e08e0b1ae6124c2279435037e2b3c44385f30a1608cc2d5861d084a14da705ccf1018a336c20680a105a60b5401a805d1a5206846f18a7f10f623846c1849504b2364470584c90d423662705c5ad1b0534ae095814d03224672693c73d0ae5335615084b90c721a52443c041110d2b8e16982d5081e4482531c87d281922262a98cd490ab013c0b188f68acb011413c80ad277a1f1400790c502fd0d2e092834b025513e612885e5270a0edc106443da17e55721b5c319064a0fea17cd2f71c150bbe228809285bb03e41b594a6844f12cc03d84450a06017421685bd081e028407c9233006905f637b86ce822f17448ee40d585de17a4106400b818a101c00580d501a201545659461022e388470d8e2504f61d34aaf88bf245a4bdca6d8e22822f0354005925b02fa113c06a800b00aa0344a308acb093a101c16e900b1ffe00fc08b8fe104e6079417c82271f610be6319939501f2069c8119117259211a43d88a62822f0354005805501a251848058d8d15963ffc24e866f24e222dc0d3846508d211ac7d881171f22470a16ec17d089e0354005805501a22b2c16e82f91a563fdca768fd685f31a7c20388bf118e4bdc44092d105f24e547d194ed1f510be67ef94ed20110b760be844f01aa002c02a80d128c22b2c203866f24e222dc0d3846508d211ac16e843d022e171c13d8ff71f4e00fca90841c822f09448d680a1292608348d98a4d041e2c4417c811f1c72031c0f583270bfe21242768759022d10f613d8d66822f045c36787730e750b76203849d00160354068805502fa113c313869f24e2069c45b84650fe20b742e3955d117e4bdc7d4803f15c50b761288a4d041e03240f18287298a3ed20bec0d50016015406894611596127420384f91ff640749388191034e4e747d640d5818a05f46ee8e21001603540628431093a0b7470e8c271c2e337466d8d271c4a0a0c2038d9f0b8e557445f92f7245a38249dc8e2285bb0314a36843d1c4a0becaa5856481ab03140be800b1c360b747129209018a05f46ee8e21093a10c470e946d01aa3edc2b2c045018a159206ac0c502fa377470e80451c360b747128cdb19ba002c203805b04a2179410792b50066569c06a8e2285bb03140be8ddd1c42002c218869f05ba38746cf85eb1c2e010c96b42dda8da024a0bec17d0016040c24e82dd10aa15ec4448f75184e113c01c805d00d654c424485e3085e4ac427f85072a66131443d887910fa29fc42f87c11bc650d40458191235e17cc11992a125453dd6081827d0af5222613e805d1ef63dd42f78251270a455c829955109fe3f3242acd7f1af60b7401c817d0016101c42a8d27203a2224a7987c515dd22262a1854920364ee47d648558c6635fc6bd803900ba127420380a11ff609e4444901d0912178c21784ff0a0e06948e895a7015a406c3e284b710aa20c2444cffb04f218cc01c81a50e9a4fa43e688c7226a196a2fad55f118e220447542dd9d4a113c0be800b24123aa416e8c271d3609dc2fa48558a8246fa16ece9f089e1274203869f05ba1d34aaf88bf118e217c97b922d29e62204a318e911d4e1504261850b03a212dca7b417d9112002c8c48855241648740be900b04ea0bec7ec417d82fa0bec13a8095089e3554a99862e82fb113c035849d080e362c6c3953104a205f4319862f26a2214c2e388310abe474a90ec44f243a55142a493b91d21487620392672439482e081857b1d523a8417d8e9b020615ec0f2844f093a101c319920b27723a442a4883521aa218443d94350cee347a905d5451d4e20d4a8a4855a312002c218866f241649ac7bd805b04a23dd42f28854a4d7482c74f888923123aa467a8cf10016101c1398e9b00b61794128820f259600cc93380d52a89482e8c4800b020622242bd8ea90862482c74d81e51d3e127420382271d224b2c20390ef24ce515c2a0926b2a894b2e227921d90f63a3c756520b8cde016c2f2825110ab083c0f681eb0ce3183c30e457b8072113c035849d080e215405494770f8a1f2453f885f0f8221eca1a9463011213143388135068220c40a984e30af61fa4892850ea31322240059189089e487413e844f243a1a7c313849d080e3a8401f82771d3609449a885c7083a216c4298857118e546ca795189a416113c8c485f4a44b53b474d521d8d3e189c8c48ea1007e530c5718e9b0b8e09449a8520b84fa0b728c4c0392a7d222627c9007089a3a94049901d00160bec44444f99afe13e47ee4889889a024c80e80391afa35e400591891ff63f740d2805b0bca094410781e304f22224056517ba5ee21e289ac5c71b3d3f3612891ad1f9944661a292ea8833171c20c40d583aa0352887c44b01253ae63138eb8a1c70a0ca9f4fcd860a47427c6c5eb1b3d3ae634f91189b3f0174281842c9a5b09cc89a4c3780b609441798c369a4f122402e85e3085e13fcab64c3b8bde12248bd4c37825600bc9dd49038072) (q (ReplayFast.packedGroup 6 0x5c4d494798c824862421d2f900ee0a84a4b8842a8c721ec2ae93a8a46718cc9195163807e1f0442b9163266551262d986a4a88b1144a61543790a2005c98b52a78926113c953543381ba134aa14c94b054d4ff630391df27f31a444a58a2ca79f034c9d253bd889a47229cfc8510c0e26a403e82b32a4e0a6a8c4c2830d3a189c8c452cd80ba4b329cac0d909b14e4e13e9558a723112c9c9537d8e861d3480153218a8613dc0d0932121254dde0d29142a6b3010c0544b2f965e08b436583309d2b1bbc74a85f0a653006c0118096a61b009400e8096999f33346648c9d999a333a64ccc9d1992333464c4c9d8efe1e1c3bc8c9c999f1e4c6674ccd8f321e0c6664c998efe1ddc64c4ccd8f1e3332981c86b11e91b9602286e5015945ae022916b083d4bae0e0914f21864952966c50315210b762ab82dc8a73147c29c52cb83464c328f4c03b23d1471e27791c6a593229c2c552a3a9224bc293fc5530146103ca14526b80ea11143098096a4670114202854910621f1423a48a9835622a288bc1ad222d48765288876a41707442d25203809a5182858c0df219d13ae2da84eaa0ef00fc20e4be9807202b25f1c0ab0f9a1f2c463910320ee196a172c339021a0b921c2c7010b7242c21bfc38506fe2fa45f0837d17c52fa61c6838317d1331e901920b19221e1c663520b8f0a1e7464f52038f321e5c3bf8c94a387016c17982129d273a1c0cb8e928b8b18ec2e251a786ae47e28d1d4bf0fa5467613e8f42a3131d0c4c8516581920f8c063513580a2480c04c44eb890e4d620a1c4eb02860402593c065164d29463fe882114a136e609b8db8a2434b34a1a50bf87b60f5439d4a5f80be094452f4ecd94fe126413e8aef0156001c0c88ecc82df29fc577800702dd05ee3fa817a9f9b03c40f287ab0fee05fa7c8d0c124213dee24c8a669eef156c8d14a1f943e01a27bac2510bca0832732c6070c41382e062857c9b1311a458a4d6381e205fa695c5b30d424eca68fc5b30aed334e244929a990f16b4a194c778f6252e25c8d0ad0c412dfe24485e30cc52a562f28a9495c706ac23e4acb870e18aa3adc09f0eb5273e225806892fb0794462c0471eed1d6e0268ae28d9b21e49d4447d863e0c8c16882d5030e49fc950421184f23d0a09bc1371ab6084423e8d890d9a46346b546cd826e345c1088d5b08fa362491d8cdb00ca123424c840508a200fc3668d2900aa28ec0d381ad1a8615243ad87d30d4e20d420e862522ed1d6e36386bb017a0a446c8875725bd1b361088d5b026e11f46c4923b19b6345c22884992326215c43e935b0b66366223ecd17093223146b586cd19b60194228875b1a5225f48c9885310ae431c43e80bd01764d6ca07940d050e16ac6c88d8316fe12d46b9847d272125f66b586cd19b6114400b80571aa653b487f8d9110ae214443e8d731c16347a3adc8c51ad61b3466d84510c8a1b1c35d875b035a1d4c9be475b8c8a1b1c35d82d1059e358c3ad874d190e31dc1c18c4e8d9b191436382d1059e0b5406d804d0d9a058c42a8acb024610046b181a70e9a273c6a146cd9ad6027c0268ae31ae6112c06d86bb0d9a34a42848b90918b103404f805912fa345c1908323084a020446885c726f213bc02c840d013e25f4031862d12c6064469588c50cb609dc4e28d52918b126445f88c5218e440c05d85770aea06ec2d585ad0a822c546c1442581b64432108c1371ab633c42128d6b042246546c4805304ba297c6a992d50f96440c3e688c70506334c2e3862d0cb634ae3a18d9899a746546c4895f1b3e13bc6948d99034216cc7324a5f85a60b3c52f42119ab604dc2128d6b19e2345c66d80390422113c6b98cd3014e2e140d08d531f1a34a2669c06509321f148638a6701760a1c8cb8d9116ff06ec16882d51352506c23d8d83031e07046a142119ab604dc2128d6b05a60b3c5bf8d5300be17ac128821096ff33c466d81371a2e12ec0728d5b16fe2e1613a89c096ff00e424c87c50f92431c3e09448884b33c42128cdb130311440344425884a354c6788d1700d2112c6b9924704ba4d3c6c88d2903424bec412c7cd0f624712212c42508a20f3466d442580d233c21e6c24f2ac504de6ad8137018a336c2128d6b08a2028425d831f05a60c8c16782d5079a33c406892f91b22002c6b9840f0ec623fc4708035050e077402a80571a52354c9418d89091a2dfc05a82db0356358a1e6c0c519b610946b58451079a20946b9898111c236446c1849719a6354c13a8b8511f9334e2128d6b018a336c22888251ae626046c8849700b634a40d08887170b16c46cc498181260fbc6c44825818a336c2128d6b08a2024c6c4803f0976002c6c88639160a17cca1a886110ce29fc35387c31bc6493c20e9339286e45940c881a109de171c119814d1aa6469c69443cd818a336c2128d6b08a2024c6c480a1097625f44c0840f08f235cc0058d91160a17cca1a916110c2219c6a982c594fe1a9c3e19164826f356c0628cdb084a35ac22884bb05aa005c031807b1ae6002c6c882a1097204dc67880931b1218e434a85f3286a21844338a7f0d4e1f0c6f18191034227bc69441379ab612ec03d8d7300163644150849300c6005c0628cdb084a35ac2288cd301720344a308d89026e46ac6a94137807e101436586bb058a0b440f890ff03ca) (ReplayFast.packedGroup 6 0x35ec02980c5222a029436583210906038498e945f09a655c426b860f152212a42d584ef2c2a34a418f8321055e11f419181e11a2e1b1c18f8775183235342a493229833350c6c881c11831297e6ad8d9914be354ab15d2cd1af5366666d8d7b1ab6589c88a804309060c8418f831506460b4416a962903c2345c6c192cd1a5206848618d43031e11c423d85410c52133c3e585ab1b32440c8b495cb0e7a2dfc9c74be385061d0c5f15629890629f62548a7cac4f120c8754aa185a20b542a98aa0ac4b150c2d69168a193432459350eb81b243aa88ad11519e1585618f832305a20b5496681e1031e06c288ad35f1af5333e078827703ca4454b0a87ab0fa6207405d81750c5532861228ccf1941339609b8ce4ac4700e44c848fb91f62702b10c55d29952a1601c8a850151587e24388b6950b2a1499c50c1a1824d2aa3cc407093e51e2b0ec59d07ce051c3b886c50a3d5866428801717ea11ac32084290856139c585439d88a200fc03284990c9e131c9709291279621e410c8341218e58641ce561ba5c24a449e4887904320d0486382392c3302ec407961787a604cc4265615a1de0794885801502ef05dc315561388a24a42b08c06525d9583e2d99006ac1b16cc2d7901aac17114420e56098b3628b2a0fd45b283d4c0e9818fee8db3011436c841eac0f104420685089ca339442cf55a58aa656925a3c1a1168d58168d793faac07103423386690be130463bc8c108e1f0f5c15a83fe8daf1b5c38756019e160a447f155ff9f4609dc7d855fd81d657b4071558d8092413c27b958cabf757dc7504f5584123d52121c05104853d567aa8e82abf3013405755f783423d92a98c27d2a6157d60d08f60abe7113404955f1849e57a2af7c6a3224157b624380b6a523126494855ebabd6188a9fdd3fb1d3557ae85a86188487090c740530983824c228bcc4a322f157a652690d2905320a42db5485865a5212217c489085d00ae4d3802b0069579eaf195329c8b3fec722844f20e14c0e2d68fec88a74c0c22955e59ffe06747d855e388ca11a42d2426984f209a2af0c3d903b954f6605878b0eee3032749c1991f513a060f5820e9cc73a040d08e629d033a0474948f3843254f41a186d711e5577e0058e1eabbb3aac0058ea2a7271294313939295632ac47fd55dba14a188aaecc6a31841304e2f28622981f1d1c5398ffe9817302c607877f182551b6a36901aabaf09ec7634e81abae068c0ce8e80abaf067c73155d5850a1d345f155d387aa0dc2455c04125ad19de1a18946844719dc455421f8446087aaacc19b2ab157462a185ad2b71298e4318a628c93027caa2456f8a8616b427b919310a6216442b9405220621f42b7864925a1573e3208480ab9b400cae5c74313c157262be80eaab8f5034aa28ffcab8b06444b15325a18e20c405d8541264954264299192a54f124c01f844d00d6381c953887b10f221f4353885f0f82106c0df808b09e204d41a095090a1d570e4a592dc825b01b424f812cab83013406780b2933f12644298857218e217c43e925526aa160c26242ada18e1f04156899e843f087c01a45bf8b7e00d2adfc7310ed956f612b93d08dcb174437255bb880a48b2adcc4f7264556de2d79322ab6b1d1c7fa4c2985b6011c6148114ab671be410950fb814212e487d55b181a2121c87555af8896464a21ec43d0155050648283e703b607845168141031956b61da8758ab3f16fc0f749db8c5a079432d89db04dd3076025959e98371ad436185f098330a4460e8c190cea306aad3c05501be42f272dc4351cb513ae06f84ea963f06b458f55a1864a0c5c1305575890e03749c141bd837a4b82aacc493008a11d4902c50d23a62b7453f92052ab1558e92a92931c0d556643d8e06aa97154c40991fb12e1551e31c84b5237d4ade35392b6a3974c9c36650c3a396430c9a148878342221aaa2c05918de122c25a8fcc944f289c9d4554188f64722a9fc277215d54ce25484ce976f54cc0858bb6aa672ebc0868be4a27b150c251913c8dcb0a0c3725205a40a1f12a3cc06d11914dce38d932ca4b3026c04b8073245d3f362069259243131be235947897db0a945994be78aae15545854b1f891a2c7a5f0c0471f991ea623a819b26e50e7610c87a8872f0d7c7da438987120e0c1cc839717d90e261c48be1073a31ba1c4c38b07122f9a635c399071631aa728c47108e61cea725ce511c9533361be8395071a31ba664c2451992333464d4eb19ffe40ec13b8eb0aa5301d40299153012e14943099584a867014c03a80989933121ca1942458ebe32620f3c24503cd1c6638c9546aa4f17a4aa04e43880e390aa92c05b2a4952a612294a8aa47069c4b15267880e499a858c487216148fe07c923e85cb1b8c17240d584aa03520adc07102b535ee09b8d7a95f3127c57c48cf8942233a8a4c04922914ec625093b0aa431cc42404c3198624edc065551b8f8a4beaa8bc0e102314766078819723b154562029517281953ee03294f785224d2aa79d0c710be5262a78c49900ca4a549ad412d8d2e1a4414385f30259536e34f9522a997101ca7942e78d460b9a357c44b0d5d531603a82570bd6266488fca0912be119488f54bf80ea434a476c41d113215ca0a7c3d3068208640a788eca97320040e454ad85224b82948c4c7252247aaa53c8511356)))) (q (q (ReplayFast.packedGroup 6 0x481a9a2d1b9278238228dcd1af1f5631947d1890d1f6246e47d4844d012643fc748885321620b547d984a90c4e50147d751b9a35e3eac2038c651f4624347d891b9095612a47d98faf0c4e4d7c748953925170a0c4e051b998ca3e8c4868fb105aa3a4414193590f96440c24184cf1f6a45742da82092b963eba8d7c4a723720b54748848321d63c14a2f80e11c1246bc7d98c65268946e62538c651f4624347d88fa90ba20b5474882832372382403a8823009e481e7208f52a37331947d1890d1f62129c16a8e9105063ea42e891af1f664a2c34e8fb4a35f46bc7d492472162096470491b91d2146be253840f1a8e350c24186072c3221445fa869112961a5401096090d1531966328fb3235e3eac6a38d432b2946be6328fb309564e64748890d1f62351c6a1825128163ea4049844d1c12038486c809b219e01c4039816708d652da632d3991d2224347d88d470cde0944a058fa9012631947d5844d1c12038486c88038136200c26b4c659f6a24347d893991d220944a058fa90126129c02295810d3a3ebc96b88e10a3229f42da8fa7004a11a42cf93df07ce2c52486cc651c1203849c684a7240e09744864c65a71a12b478292071f6646bc7d18c651f524d7c8cc8e90a35f4e34239848522c131969c684a71f5611342568f0509523ebc24291af1d22569c06f80b51ea606448c984f70a8621648818c64a71b4e9406f80d901c23a4470492d9271a3ea49c78fa300d21794128844d0c4629347d5852708854e3e06c8f0501c2382406f8e91240e46647d9538d81c2382406c8f0501be3a449038fb315fa4d168cc8fa2a40f43440708e0901be3a448e18cd323723ea28e1c48521d546e67828045080a351c6a1806908a211347d68fab28363ebc2a184a323723ec449ec93d15dd46e62558639273e4e928d7c0b900d23e92879c4b51f5d432e225934f1f553666748827d258915ee8298e911a8615ec27f8d988af73d548298fa91d22031407385030072017405487c510be15ec7d5924122ba3ebc2448c39085a16b496285c7144e181c7d9457b9d2203140738f5520a63ea402e81a11a8e350c2bd94351f6617cc6378b04a0a73a440229053219602a499d8a7f0ad221eca068e0726a63ebc7d592411e09432e7d290531d22024c9628f5508fe0bec8d750539f4a3d5474884510896039c9748faa9bab0bcc54a4dcb9f5e49247d54dc7890610aa16cd38504a20bec16c45ef8e9a45a227fc0a51f5246bc1048d4708fe122482985ef0a0e13fc8e191d103da369e335874f0d9d369613e8f189b3309f47d8408d8542079c25c825125f2032c1608017004a02326c1c0c900ee0af4a4b824c9ae70f541d483fa9aa70f6c5164d3f87f64fbc1ea818a9a7b0bcc02d94ce9a470edc71a4d218dda4fb24ecc6ed069a0c020a4c1492689046e08d83b10dda48aa0aac13509ba043428889d902a90dce1d7837299d356fc492866898cb15d42b8873d0b56507a631c14d013524b63a6955e90ef125c350944090db034445b477584ba4f5a365c12502520bcc0da46bb8932125c73f4679889a01a2191c44d27190c56319849d10ed0b4e1698d7a85ab037c98c42d385a6356c190831f062a0c8c16a80d9095a4e949c742d59a460b4c6ad8321063e0c5419182d5271e0c7c25484ab094e11941908315059e3dd487986790d7633a406f80b5057e24b4a2d46bb8d8e0c7c3ba83210d96183c6b9844d1b220a446338c650cea318a33cc069089a369469091991b950b5669182d31ab60b5435d93a501be33c433c80688d770c8418f831506464e3a16ac321063e0c54191938f059e3dd49d280df19e2354c68b81e504ea46644e090cb23723642169cd7b1ab60b4c06f84871eae4e64ad3831f06460b4416a86bb270655c40f0818f1ae6354c6948d1728f2350a35dcd7b1ab656c4169cd5b05a6024c67842d385fa0b4c33c8cda85a733c46bd84a70d8e0c7c169941b0a3229f42da84690ede167a169c40505a6215c6c185430c5a366443642d39b06191452f8d5b0d961aec16982cf1b4e171c2f882510416005c02d8851209e34f4ac08d3e9b4f356c1679369008a10146a985430ba20a0c92b862d1b3221dc41887cf117e02b42b6865a9b33128c2508d1704b23642691c2fd19b51d6e31384a510ed19e62268d728a9b09ec1e6c1e50ba218b487f8c1d21f2216c1c3920685fb356c1e68d5b0eb60bf4062854d0cf204dc6918d0d1b4e353613a8f428eb70bf43378d5b14be1b2c35d8321079a48ec3ad85f10c1e097430e4d3b85222aa6021827511f1153669d8d5b01c20bf433783210d82097455484d72532026c253854c9a77356c07082fd0cde0c843608d3a8cf30bf43378d5b06421b0433c80e11a9a34eea29824f1a75353652f8d5b0cf2038417e866f06421b046a68dbd090a09747ab8d3b9a762a726a6c6790c8a2aa652f86bb1ab6038412e8d3b2a9d0bf617e8d5b2a2e35ea33cca5f1b710bf655482fd1b8e491c6ea42fd95520c8c6ad80c5063e078416882d51af6345c6b980e10eb601d4a298cf11aa655c413a818f05fa350c33c8d2895530c8c6ad80c5063e078452f8d7b1b0636446b58aa9216233c2554c0c51a2e127c6bd80e1080e0c8418f831506460b4416a80452ae243440c7938f1a8618b413e819b1552461a60cc0e1219d297e6ad8a5f2c56) (q (ReplayFast.packedGroup 6 0x3c4427b804908f243c42e3841f10b2440c95f85749e0b150c3a191e685ff1bcc17f475d81e2152427b919310a62164862875d22063d72766c055034e28ea476c1ab12c5237e33486670e7a171c476467d843a19f446f46858ec22c2434284610be6162c28595849d23120c2134e0990ba1f0c42990c72831372e27b84050ae2224c44b883110ae18948bb904e9b33225441a92c10ae5360e2da92c29a8f154c0c44ccf808e333a6a2c5ad0a86499243fc87f2819350e1488277246d256e12795f1261a026c10586f712b5350625a88532a82210a68fc627093209f414888f9000a0004860924a98cb13bc9cb4b2381f23b3258cc291269620647c8459b89d2166c2ac4a5d869e08841304967aa624fea486c715268505ee9a181c10a9603c40bd87d29087112c4298857274e21f42d58e0681ff03fcaab48419a3633f46bb481988a201948b187d52695200e8b281dc8c631214878460d807e2c8c99945a380fe1834222408d811a3e922bfd4170c0e501a27fc0dd05cf121c867408d89fe3ea42bf8e91011a38240628f0510063eb450f844b1f56491c7d98f430afe3a4417389668aff0234704825d009a036c9eb8fab09fe3ea44018fad08960b9c7d1923b1f62436c94144ff811a382421284fe8af7485c09444ff811a382474882e71f4646547d88283008602a453f887b09fe023470488031f5a0314782849918ca132227fc08d1c12200c7d69195121a3ec2173c4ff1f520b9c7c68f5289ff13fc748808d1c12031403482e71ea60234704824f1006432c7d642e789fe3a442bd8fa90c521f344638afd1f62200c7d684ff1d220b9c7da457b89fe3a440468e0910063eb48d095d10896372a27fc08d1c12036ca1d8fa924fa0644127805127a257c4986809b1ea6171c105814d020b0b5cac6408d89fe3a440468fa9138a04120f4c62d04f62972082c4ff1d2202347d4848b013e200c7d68d471a8604142278fab03d23ecca5384b10c0e58645fa8b19053e582434841e9811a3ea44018fad09fe3a448c68fb111a2171cac38fb4820b04140f488031f5a13fc748808d1f5223dc78288af00ca21e486394f683d3200c7d686a11f6904167d184ff1d2202347d4848b1f66041494d8fb0820b200c7d681051e0a1264032803d1a8235140f493cb25c2131c9488235046e21ec43c882d21de431c05d83d302661f7441d862d04ee079413786590e9a4fca0f4c803121a3eb2082c4ff1d22023447b8fa8811b13fc74888031f5a351c6a181e91f62041478280d1011a3e8caff94451f660b6625c8842811b07a47d884ff1d220414782862d01a2200c7d68451007e10146a38d43116e1194046841d10b6214c42b88c710fa0b647d982a11b050b6624b869f257a4c9a046c4ff1d22041478280d103d23ec431688031f5a11442e3808d04a23ecc526869f00163eac2bd887b25a20b622bdc405263e0b664708fae820b07a47d888031f5a114401f84ff1d2235046a28065020a4d2c3e987d521de1a9c3e090ff083a4ccc7d185c7073a08cc02b94c1041d04164018fad03d23ec4032845109fe3a446a08d45050e0b642e385d11f46015c1289369041e46cc0f1828d05220a247d982bb020a4784232846b13563eac8e487bd10a627bc8c98f52820b0fac16b8d41007e12646a2839d00ca1144202819107623e9c2bf924f0af61f043d5933323d613840828341235115ee420857a8aff216c42b88450af721f41d1864d098d0b6624c806508a200fc202841d25da214c42e8857218e1f0c43e80bb26664d4c1e9813304320d043ef8801039218b42bf959883d313fc748857b1f46444c0688f0503d20a449d08fb283d3200c7d684ff1d2215ec7d1911301a23c1403282d9091a1914228803f26924d2c3e987d521de1a9c3e0924f083a4ccc8b086df068218940f4826a8af70b6427f8e91091a200c7d684510af63c140689461002e0154a088f531f66002c7d58763050e20622bdc451007e01942bd934b0fa643bc35390af083a49a47d9457b850e0a447d98639236e43c47d585c7083a214c4cf90f323910b6627f8e91091a200c7d6845105b202d48f180d11f463c1424c916310fa31949ad42d989fe3a4424688031f5a114401f82d90cca4b7c2e38fb3083a215c43e8e8f1f690b660c888031f5a1cf416c85c70bca10747d1885904e6440c7d38b1f1ea63ed427b8d1e85b312344018fad21e23ecc16c8fa7163e3d4c9d58fb485b31234333863d06f209cc0d982d91f4513fe4018fad09fe29fc6f180a520a6168c7d444ff8af63ec44018fad007202946a186310152378c82984fe8c631efc2d18fa910063eb422880690f92215c01c841d249e21ec430940d1f5e49047d58493001618c22d1c57b1f62351c6a1956e8af7200c7d6857b1e0a126403282ef1f5219146a38d43235e3eac6cc87cd0f8a29fc46990c710f602ec53381bb050e529c7d986270d3e4ea49d785ab0b463eba6ccc039014a02a46cc8de2a35f200c7d6857b1e0a12646a08d45089e46bc43d887910fa29fc86387c125aa4c028d7c8031f5a3c149a98c658b663ed22bdc8031f5a02942bd8de314fe21ec632825924823ecc7d785ad275131967d588eb121b1a8c7da4803a37238244868fa9235e351c98e80e104ba200ca16490d98ca3e8c4868fb1268a3a4414191b91c1203842e8825d27a2) (ReplayFast.packedGroup 6 0x28941318a4aa1730e0c1c38a24a0db3fd425d8027081e4064815906d1e3a5044005902ca0db42e4148902d081a403c7da840f20323fd423c84670066007c23791c910a643fc8368fe4a173103c80c840d201e3ed47fa84670066007c59f92830fa63f94353906d916e094410780db0b8e41dc714505388ce007c0594fb5881a103c80c844b201d3ece34f94ac9f63585c40782389f5f16b4ab14fad8896127c90292fa9f4f11e42338fa68ebb0654024875c9f5712dc05085512b9d3e9602780db1f1b069c0574da585224d02657c6a30d4241b2656c63909561a5a4aac5b312a9329601f84511a9d328e2a185af2715322624a959a83bf06840ef4c7989ee4c548274c518a8606848b44c2b8a8613dc9c4904e913b22742ba4c1fa616413a601c297091210aa5ddc25d0c4116fe20985be97331ee49f74a998e522a6252ec729076a456a4fccead04fa40aa48ac2d314be35aa0cfcf65033e3a82415d4811056068c74148b584fa4072415d4811d3d11b6051807129790b7e2a984b72415088e2cc85b682b30f641eb80ca827705645dd835318a227e416f86170c2a32d46568caf0dba319c2368223116a32ec49083b3075231e4644833902751b761eb82b107fd088e36d864f043a088c0fd86dc85bf2e640ac8bbb18560d041a9891513f231443878c6705be32ec17086dd94ba31e2170c6dd03ea20ac17042df86820ed41d98c0318f204240fa82df105720aca004a5d84c60e9464449f99b4a0fea48ac37902b22eec1a983fd27de0fec60f83d70266319c4fc8c791a42483408181f104a230ac1a0821902a6245411c49f986a60de41fd83d519120e0c62845678762452a1e7c2b114b905662998cab02b231e408d8c030a6215a4651415982b214cc65583530a620fec65185691806159c1da8cba82b327e461583370a6632ac1eb83d907aa319c60f8c89043214c42958fa5194632940ac8703079d27e665a853319560d4c29886170c2a14ac6518cad195e32944fc8f8d07fd27e61eb83d918ce307c4fc846c9f5347042c74fa5826604e45dd852b19490dce0c083df06e53e4610d823e9f1b0adc5cc4da587ae0f546338c5104c63222289c7030626223c289495da41e0332085c10f021625723dbc7b71ec93466380821d2c2d345e02592fe98bf1c24116833098b71a441168696989712242144c498c721a42623c53f0a6e1c5ca7346998d32382a60ec483262520be19c882e976f0e1c5e643f380a62a421e6c3f30799298e385950090ff16b42a18495054212e443f858f037603340318a63087521fe451887e963b010c13a8abf89324bf246eccbf19821e3c64748278d423fd238ec10309de2edc690853e8cc31c2c38484408cbf129c96c45f7890a199a27ac31b062e0782201c65f0cc212021f9c3f318921ddc62343f38f061df462d43cd98be312c3c78c5c852f4974aa341ff85020b6c023955d21720452079cf0d01e617dc2068f1108ce007c7d28e731e3a02cc05b80df035606b478a808d2af63bc2079c5f701e63c64787827b141d03ce2fb8f53081a3c440ff8e7301e6346c68b8f5d00d20ff20ffc40d1e22103c78984f5003e119c05b8403003e119c05980f3081a3c442078f1308f2104c208846f1a36345c7c68f1d07fa48ec06f82b51be23c54333803f0926171c37794510d9e1a8439486971e3503ce00f80f31e160a5c78a81ff079a17dc50743cd84ea39cc78683c981be51820ffc40d1e2217dc0798f0b1e3243fc42d880b0e3a012c0ff9283185a3c321c7c28705750a5e38e85f7081a3c440798f0b0096369420e885b118e202c1c78f1903fe18b413b9283067a307432b94c3079a0f2410c8297104e0fca1c7cf0d0e3a17dc2068f1101e63c2c025841d10ae21f42078f13092636941c78e73247637c49ad88eb0f3a3c721c7c0f31e16079438e85f7081a3c44025841d10ba1f3c6d28d1b1a2e09d405690f903220b5c1c78f0f1eba0f0a38ec0f31e16103478885d11e32171c23c84670ccd03ce58e8da501e63ea473945f79f223c32079c40d1e22103c78980f309eb112c2268f15278237c2079c01f08ce02cc0798df101b63c32079c4110826345c68d85e50bd21b3c38e840d1e223c642e381f1081e3c4c01f806b083a21743e1808b067a03cc2848abe81e71034788803f081e3c4c035801f08ce107442e87c30112022c42c910310a6217c86280b70322345468c8103035a069c787808d0e9a15242ba80f309ea13c40a987e90fda449446e8815242617dc11c4abf881a3c4477884f7157d2c767868033003e2c727d4cf0d1f4b10347888f9100d136967d28fa91ce636945054fa99f523e9478c840d1e22104c00f80311f563c2c2e88aa70be21bd437b8fad29423bc27d6cfa51e3210347888fab1e16174455384130be21bd427b8a9a9f573ea42068f1108ce00cc00f841123c206b477884f7153614242f495b29f533e943ac8f8c9f4b11e42338d1b1a2e3e947d3cf5d0cd13e967878a0b08f2119c8b082731e153e8e29980989f1b3c3c78e87471f1a3c3a7c8c40d1e22103c789801f004e112c2268f15104637c27c6ca251ea609ec78c4f5388f2119c334440388f2064468d8d17163e06ac778808d1eba19ac2e384031ea63c6a7aec74f0ea22792201c40f1e2612742a4840d1e2213dc02484032a22107a7a9c549081a))) (q (ReplayFast.packedGroup 6 0x42ea4a8cb0106fa03cc51c8e5312a13cc6233840d003e391406f80b29ca7103483a90f31b7a36feab48e5292a328e458080f3081a2544351907504ee41046dec25111592546079837d14722c0483a8dbd12a1172623c846f07ae17226dec40d0066007c12d83f704163ffc139904492a30df42068b0101e62a0451c907508de11e44a88dbd07561a5c13183db07f60e9c545878b151d36f615a8fb49b773cc47164a3992a22c041be8413081a00cc00f846f14721c5c7448dbb05aa0adc10585f11c5936ee6de895114720d4c5808479081a00cc00f846f1d120b5438782b70d2a082c30895691b7628926dec95114721c141be80f308ce103484390890e2e27946de869d1b7d422623c8477217e0e9c39d508794fa52ea51cc3530e0a0df4079847908ee10346dc960f147216dc38b89e5217e0e9c39d876715032a04351869d21112a0684386a1211928e658080f30066007c0138031162e1de458d83db07f60e9c50a8a8104c628e415a8930a257119c237912a9f1f07ec8224dbb8c9a28624a8c9511b7603cc3c68e932175254684180f312a2007c0188f8f025614c49058eb30f193e3e84180f3081a42ec3db89b50f2214cc4d14951a1060df4079840d003e00c409190bb1b761edc4da898f12a21e444d1852d133a04343a18f8e9b770d4c382847908ee119c23792a11a7e27d46dd50bba10603cc20695fb2415420e233801f016d41d6512907394421e2c50e504794e244ec5a4503f881a007c01883b5130e048cafd4f31aad22462763c59912093ace20687b71d27007c01881230a5e04aa744c46708de134a729ced304ea4112722d07304fa575a716c8ad081a3b4c8228da304ea275a6e0c40d081e40fc820844f1c5936ee38b89e49b6b1bc42844da3aac207d40fb8a649a0b2adc079878f155e18443c88aab154610d42938a9e8dab46e45694345868a1b521bec37d160310347f441df95be077c4ff4adf93ee0d3c55741df8f1627ea087c01f006204ac2068adf14ca269c0ef810f1d112be6383872913c9255e30b820a8757290c523878b14950df6079847908ce45841be83ab122a3e9a1d5c47908ce19a420687050e0e368c90283ab079339745a28b3d0f062aba1d5c467081a007c1da80b704ea34121bec0f308f2103423783c906fa0c7419487050e0e36ec99a8dc10d422d1459e878307f62aba1bec40d079236e423c846722c203cc1d5837d20823fec767923b0cce19a4726960f04e6458c50a86170a66283c4eb808512ad0df61d583c906fa03ca3d0c7291cb90df62068db908f2119c8b084110cce19a426d872f0e521e8457c8a1d150e0df41c18aaf27fe29aa57cc47908ce19a4208866709b61ca48b0840d003e11bc3508af90d2e312430891631cba0ad405982731d652be623c846722c210342078ed5208e420c91d82731ca6113c50747a188f2103400f846f081e3b1c838923b28c239140688acd1e621a840969074875710341e48db908f2119c8b080f3082211bc1d58ffb0cce19a426d87a10e5228748b186a10c221a4483a43ab881a11e4233916107563f62502c039089e270453f8af88f43103485d43ab808609fc1d5840d01e60f242338db908f23d4cb07873d04fe02948b088a5242e1c3490686e713ca1cbc3948e93140a36d458087a0a42f103407983c91b723d4c13f916388f2119c2088667240a1ca426d50bf88f211dc1a990bf07f51e3e8b18b41167a1e3c557520f81ca3ed44a0478d8f1a2c4c58b878b161d482e4da89ad0f1626c23c6c78d16821e5c5a4478d8f221e3459e5207958a2b4c3c88acc9b6b0dec50348238e5239745a2878316790f26079801f079236d448a88229b6b007c1e4847908ce458420687050e0e34146d18db504fe48165148a1d0efe2882411c823081a3a8272ed2050f0e1e645a64823804e007c411847908ce458472e477d8efa1e1c3c98b508efb2d143be8b40a40b2aec3bf8ab2a37302144bd5163a2c62adc3c58ab2a2c71e643c98b48a29703cc7dac9450f162522749c477081a00c40c8818d1d253976079847908ce103420886670cd2136c39490bb143a28a43c2877f142a288430b8533141e275c4ab80851c392c0607984771452261c505877f29224fbc1a98a2081e710348078e5d20563fd423c84670cce171c8a5804522c603cc25d844b083a01a4429885f160103ce23c84670cce17948a5916301e611340348a0f21d609d482840f381e638a272ec40d201e452c7fa916301e646e234cc5c723b903ce20790191cba03ca0bcc35f02f103ce34c900301e63ab40d280f31d5a40847da840d201e11e42338fad23a63c742e386671c151a6681080f31d5a3ed4206900f1b3a04dc23c846723423dc4902808d033655648e98f1d0b8e199c34c5205803e00c40b181a905ba475c4f251e7869e1b728dcd5f31c5146be863885f168546a6112860ea2ef24ec33a894ca2c7103c80c4b01881e406423c846f018a002c714902d286a17cc580514b9d5a03ce079914b204124a61a789288adb15b454d514ba1e63fd287cc7d3256e1f52879c46708de037c269506da44e2a6a72ecff5003e009c41140f3881a403c7fa801f20da5184068923b081e12ec72e847908ce38a4079803f21e645dc20e50f3881e406423b846f133e210c81350dba1b6282c1c18a52a1b70df41bd8a04a197) (q (ReplayFast.packedGroup 6 0x2cb420b8af08ad72054a0143bd81e60fac3c7437d87ce42da087c417160d042e590841715c904260858a5b021225a2015c0f3077a043c3be810f00560df4079840d13da2ada1dcc95715761e14557410f90461b9c08787a1032200ac1be83b90eb1043e41187a1032200ac1be80f308ee119c206801f0062043c510818d0eb202dc3db89b105e636fc0a08a0b0f1228520a0c01f006214cc0a0410f81e60ef43be88230e0a0b3c37689e5077a1e840c8802b06fa03cc23c8467081a11bc55d8ab70ef62a8c087900b13ea1d1453943bd90461e840c8802b08ee104c2088031150227c455b83bd0dda44e40c6810f0ad62a8a1dec02b150227c455b88230f4206441be80f3082610342088c0f077a44e4375856c9503208c1be89a293e30df42068dbb0f42064400f8b010062208c4f8853102562bb42b48b17131e2a024f8c9f1162536ee805874301e52c4e3d081911602007c0188123081a25ec53881091ec92c0641187a1032203cc23b8413082200c43769139031a043c3cacb010f261e545874ab3a3c22762087c8230f420644233801f006214cc296812513b247840874a299d261422411c0f30056208c3c7498f88ee00c40c68ec70311208e4c7882314521e840c88467003e02dc01887a1032211dc1be8a21031a043a514c37d0f42064401580f308ce103400f875905e626c405b8dbf0f06282a4d8c2cf0de62be4233840d003e0bcc05b8dbf1451208e55987a10322007c018812b0de200ac1be80f30ea63a4c39489b110462a8a559c7a10322119c206801f016e57ea540c40d0322119c00f8a8094431bcc39783ad0ea9263e07987a100562acc4c7819106fa119c206801f08221d6458986f10a123a4c17980b714412c4e1be80f30f4200ac559898f032211dc233840d003e00c459e8e5d22524334379818902562a0605b87b6931f2a045894957931e1e743c38b1a842700cc00f8957042528866df8a2095031e743cd8b3c936326c458d8783162526c63cd87891699263e5a28789161d208e3c08aba8f43263c015837d01e600cc00f882313e22adc3ac83b71362082c10986ef0c2e1d4c3d08aae936300ac4f88ab706fa1d6450583b714a6103474a8a81154d208e4f8898f00560df40798033003e26c47168759076e36ec10986ef10461d4a6ddc37d01e6394c2068dbb04ee402a729ca210f322872716c9b1005637063c780f29b7b104c20681f503ee29c459486f70be136ee2068fd89b73104c2068dba96032c5c3ce8b40936326c41be840d0066007c5128b011b722ca410782511682193c82d4db983e203cc20984110c2e184437489ff166a1df45a0833d04361c0489c879d04722a3c58b880f05920f1c2998527109a25ec09a8afe960326c4512898f06fa104c2068db9160236ee37485f09b73103490689d9035a36fa580c9b1165228945408a709363263c1be80f30eb21b9c1db8a3913621e1c5908787076e29ac3c383b70066007c3738a3904262874540c40d03f63f624d8c98f06fa1d641db8033003e1b9c51c82130ea61ca42068a2914ea26c4596864f1f1d28e6209840d0be2185c45649b18dce0df43a987291689268e3739128931f0df4079840d131e27b44da498f9472263c4d189b10dda00ac4cb837d01e644a44dc8a438f0e26b251cc9a3136200ac1be82d713e226d43ac86e707731d4c39783b893e30df4079840d13db1d0c80549a38056265c07987991359254659e8b450eee2d0248fc6110d2924663ac873a8bf31bacb0343a98f22268a0a0c52d0249043e20687b680570df4580802b021e28742068141056e09448298dbe8283287420689f7028236f453581f51fb1050650e8477081a00cc01883a50762063484189ad1b7e4eec3db410f80562c041be8467081a007c50e810f1486391405982b713ee05041a383fb07aa098c5434141943a10346de8a6b03ea411413d9036821f00ac58082b5128100ae1be81410eb2043c015814116020df40798477081a007c01890f307520ed41d98dbd031a36fc90289870e521edc619812a821f00ac0a08b0106fa11e4233840d08de1b9c74487590ea6133c16a82b7076a0ecc6de89f50a5a14cc74a810f207e193c716402b82822c041be80f308f210342378db915024cd42e4814b00560d4c37383fb13ca0ed43948dbd21061a5c74a82b1056a36ea015c14101e60df42068a810b92052c58084770066007c013803112320de41d483b51b7a420c0c6960f1d2a17e4759898f130e26c401581fb128517e62fc9605134524661be8759028117e650a87971441052e1d9910682830df40798467081a007c4a8834702962a042e483fb076202dc0a09075217605b61798966828300c44a8834701e60df4206814b150217241fd83b108ee0e940c6846f08f24cd41678b01004e1bb44f2873b0ece17e497c81411232242c4a4891f121e19440b68fc08bf3119c1a385c907f60ec400f80b708de11e499a82cf160203cc2068033004e00c438782b70d2a253ca1786110bf2039410780cd13b204f4092852d2c1e285458389f1240e07dc6e0414b92a20d1c1678b0108f211dc2338033004e11bc0188a390e0a1bb44f28e8914fa42fc26790eb0e1e0adc1fa83a5076214cc293818d0e76076c843814b13d928e64a88b0106fa03cc209840d22960adc83a86231e621bdc1d885f105e6) (ReplayFast.packedGroup 6 0x348457c86cf13ea3d544dc433d812e248c3ce89408563048c2844097867a025c07982b112650cf601582d3043219dc3788af91299025e04b892b067a086423c8467081a104437885091d260ecc9ff91610eb10cf610c801f00620ed4079833d20a6244c973935d07f604a41a98a5d129a25143bf894092270ed423b83d507b25242487c78501e519de04b892a8b931bc457c433d84320ed482981b882db11e42338a2f27fe05048b095ac812f08642098033003e1044013803101e6025c383872902da24c44a0833d0f2e1b3c373894482db086404b90cd121e4bd4497813907b64b742bc87290e0e05b42098411067a1b3c373867712890cf6169802a812f00ac079816d046613bc23c846f081e25342e4893312821dfc4a28533012e149c483833d124e24bc04286110d2224ec8bb8e5a8b9303cc158c785128105b62778219122605b436a894d128203cc015877f128a185c19e416d922613bc2e4816d069e0ffa0b6c47908de0ac434a861302d9247e81e82731d79242e2cf8fee8abb1574418417d88261044167817c911f104c20791a8847f08fc09d8ab6867304ec19c8b50911b19443278b28812f007c0138096909b160c58148238e9a3a7a407c1f11b790ee62d583b88f6f1ba451c47af807e4daa18ac40706291e560628e1a8f1f0e54635477d8f0e32723bdc04508391cee2f58a768dbb12ac96c42a380aa528a0f3c2a303cd168e25885a28dab0f6c59d413b8e7a04ea369c45924a118be225862e8a6b0b3c29a46838d3e1a0a1b1c32906c517e613b87ae8ad700fc9b84567a65e564a2b2d0c5252d137613b9148877b0104a5543a9a65e2a721c5c49315b90d0e3848b2e866706642b242e18086438a111c40729c108664a4813b81e604ec3c6813b09ba0ce40798413081e088c1ed821906860ffc1a782e11722291a170c13b09ba03cc19c822307b60ffc1a38a6f047e0d3c0ef833307fa0de41709074868704ec10c84dd01e6119c00f802708de0d0c4fd834f056e1b7426980c901660ef21a1c13b04322cf407983390446137423c846704660d0c1d590730cd219441c5873b07b61cd41bb83a7131d0e2e4b68fff07162a2a1a1c413081e2e4210cc4dd01e60ce409d822307b608fc209840f0da61e2c566821907f60de41d489f70686159c5c883aa8acf03cc83982e104c629ac36a8a868753137407983390276088c11f86d30f162b341d4821908ce009c23782b70dba134c82980c9077b097490742198826103c1a88adf12ea453410c821b075642b459843a981e61e2c26e83390276088c1ed823f07fa0ffc1bc834715be29ac89d907484472d343c58b4484271ad4284416d867a00aa09dc16d0a5a13741a98705067200ac09d90bf07f60c7c1ed89e50dd215b20aacda313e627740fd89d6827705b429684dd067200ac10983bd027615b45788a750c2e1844293853314062ce4581897f066e0552109c37902da14b426e83530e0a00ac1ed8af305a63e9c1d482232106414c973870f042636e42b3422389ba05b41a98af307521c1401582d31f4e0f6c1bc847908ce11bc11184d301b21c3c843891f0a5a00ac019801f0062083c2b592e713b214cc092456b803e00cc107877a844713740b6835315e61c1401582d31f4e0ea43c7852d04460cf40b684dd07b61ba451c92e7131e1df4485422389ba0d4c0b6802708de1c3c07282230199159e2b385f9082e283c51889e70ad6295a3c7c01f004e3e8a3bdc5670bf2105c5668a0f00d2279c32681f71d7517e651e89f3143215ac532456793d628d4508856b14b50ea6296802b0c2e0adc19ec937124e105c495416d875217e407984dd06720cf41a983db07f61c1401582d31f4e0ea4298816d003e00c409181ad0ef6084c4b3416d8dd60ec4b03908302da1dea1d4c0f3240e13741a98339067a1c141ed83fb00560b4c7d380330f1e36e430b93bb04261ba423b8413082200c489c8567031a420c7aa83a913591e3e01580f302161e44087c10f15b515ae19b82e08a23070404644dd9b8208fc01580f3155e1e44551852d0a4e14cc54d8a9f12c22a5c20b84dd026a2a9c30b86111a0a278c55585110682086c2b5888c8efb119c00f80310a5a14cc0928ab31ea91dee50a879114390cf65a2879116350ce6079875f06720cf44a8473b84c62a2a36ac34707aa0e941fd433d8efe1de45a443398ebe03cc19e86d50a5a1cec1de877b14e200ac293853315fe2b4c4bd841706722ca430b861113fe055459a43bd8a5a0b3c1de477b81e61de436a852d0e7600ac53585270a662bec566897502160ce430b861113ee2cc40aac085086a055239dcaed0ef22b9236ac6d50ef21dec58746d596821e1458b43bd8e0a11e423b801f006214cc37689e50e760f541d292e7024a348219ec23f01e62adc3bc8aae847f03cc11f875f0ef90c4e5768417165108fe07983eb0f1e0c4c5a880f3082610441de86170dd218444ff9139166a1e5419e821b151e1c04293853305920f1c57f897b026a213440786d5047d0ef6189802b01e62ca43ca8ad3082e14b4576431381e61e541de852d06251e8609a84350592144a189c31301e61e4c015810b15990c4e07987930826104430b86e90c2214cc3be8ae513ee25d4598852722720cf4380821b15f62a1c26e813505920f1c189888f0a2210d4566456d95ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c08d80330e0a0b4c7ae852d0a66007c018811f02da0ff41fc812901be06e208fc1090236025c019870505a63d743738af90a5a03cc0878533003e00c41b585e5244204a40858fe701be06e4415840c8237042423792d8821f0b4439787050dce2792085d0db14f224bc5274109806619f404b847908ce007c013840f021204ec085810f067208fc3dd83db06a6289415b83fb013219a45a083b104aa1edc446410f8216042401984770062043c1a983b527de54d40c7811b0eb2007c018837d1569046e087809702120ed41fe82b70066103c209835307f60c94387846f08f21b9c1698af90d2e183c30e867d0a5a047c291811b0f6d043e01986e708f2119c0878a45021e03cc1588032821f042408580f3006619f430b8611028220e41dc852d0e3603cc1dc8527021d050638283b70f6e0b4c7ae410f88ee11bc07983b90b6e16a41b985790dce1c1400f80310eae1d64363837d025206cc0e681d30662085c0878961153e2a6c52989e3141604d408686e303ea0214336410f878e043c3c389f7150e2bec598897506821e82087cb3914ea25fc5818a03058e0cdc09a84350a25042e085803308f2119c08786e70dd219aa087c10f021600cc1ac81090cfa11e423385330a5619a408dc2d308ee11bc20783b515f20fec9f783fd0b3e244c19d923b28d9043e01980f3047e1b9c29982d315f20ee2085c109021e046c0a0810a823700cc298813b0e0a19f4209841105a6046c36787b70dce0c4a0a0c033107208fa087c0330a6204ec084867d0d8e1ad40858af9047e0c4c08d87b6821700cc299853102120ce497187b701e619f42b6810f0f0a042a084c2d3021200cc16786e702821c1423b8413082200c4367872f047706343db823a85630ee4296836a847700cc373867d08ce007c01880b7056204ac11d436b8cfa41b408587870ad9042616980f300660b3c37381410e0a19f423b8413003e1044018840f0d9e2be47ae872f031a0fe41dc85330a5a048c206836b0212112c7ac819d1f1110364d689970f0e26e21fcc03108ee1c14373841308221b3c397818d1eba025c1a9870f210611fc4c3898b04c6264a167c0330e0a0b3c19c823f07b60d4c1698fa707f50f2623c846708de3d544fa882a8563103400f8411006214c415842cf828200cc33e8413082204ec19c823f07b60d4c1fd87b707820c4c3759138828300cc04b841308220d34376813b02820ce411f91390e1e432c547414180660df438282cf0826104437686cf0e5203cc3ac83b3079205041dc43c9803e119c05b803108ee1c14167841308221bb4367872f031a03cc33b8f551486265a1bec2cf0e0a11e42338f5d22c248321b5caad1ff505f60d58a3a82ab09442f8403382fa055404b8413081a007c013846f01e60ce437783c905a600cc15b91e7069e0ffc1fe832907b20ed47ae80cd2bfa095c2f8403382aa0b4c0be80f3012e0f2419c847908de103c997803307fa0ad434b836b075100ce3778413081a00cc00f83b31eba25e20bec15502fa0df21d5c451089a40420bec15508f211bc311817d23ce1a5a1bec3c901e50cee19d8b1b109a275219dc33b139616044e3433b8b0a162457a417d8c46223c30c415582fa05543118097047e0cec1ed82b707fd0cee11f834f0c45095612a844d0896398212ace5908a2424210ccab90c4505560be847908ce1ca40aa866718650556079815502fa19f4085879904310556383872906fa05f433e825502aa2994529841714b60eac19d80f287571bc4383872906fa10342088a5d14510df6209841112610cee535879714c109560be821905a617220aac72902fa19f416985c9021641b41ed80f30f2e043c979815484773d544174155812e0b5c29d935d21c20de415b8155128505f6483817d075608fc04b83db02762d2419d823b151e09541fc8a252172243a12ac13b07b60b5c23c846706f219a412a8b3706fa1e344e84255881a306c456825504a20ffa3c6c33b08f2104c2bc859515fe04e44a1894703e22bb437a9602847704ec20984110e6a44e44828ec725e61bd42bc89d115fe08ec57643ab8f1a03ca0bec13b14e208fc1ed870702fa1cd45478413081e03cc48e90ad0756098c83a491d868e025c1ff82b70c41243e89d89fe905f267420b89a6827b04f429e467d8cfa2b14491890f159a0b4c417490f95ae19f4562890f159920be57c80f30dce1e5c568467d959a19f4568882f15ae1dfc079482f959a247433e8ad1012e03cc3cc8a97056e0d3c579467d8cfa2b5c09d883915a519f648e861515921c041ab8acd012e04ec569853312ca03cc30b85270f0e2b1c5608a97026a0adc8f3816d07fe28c452b83c5043a19f4163882e923b2474491c13b15a5247648e8ad1159a025c079883915ae1e1c54b83530e1e35cc5188a7b04c6283a41cc6e7107124763868623159a03cc09d877f15a62b5c483c6ef10730b4c57c421984322ba219ec8391c3d086656884171649025e079833d012e086400f8031126e248c4a0891d12661e644a2852d0dce14cc4958af9120e04a40868d28926f086416786f315f224ce0798097124625043c3894c92630b3c37986ce925f0e3450349278e0a4f0a1e5c7292ae50cf619e80f2878f0f2c1e38a92823f047cb03433d867a24ca1dcc3b912ae2a8a33bc47908ce104c208846f059e) (q (ReplayFast.packedGroup 6 0xd360a5834d104e3fca1b9c6a72566499a1abc7f301190d3668e912110f621e443e87010d4e217c3e08ff31ab20d263699266867300fc0b641d59a4608320b6c493089e34749e4945125fe448443c887d0dbe13dc2dc885f0f8217540df87af116204d41a094dc829705b4751814b1fb6075480a92d514fe21ec14182cb20310bc60d28ad485971a8c3a185b3137a13220eac1d5200a334c19c41d582da3a8c22891a11ece0ce40a58fdb11d240547f5806919aa182430084b9054249e46bb813704ea4cec4e084ef0f921f2c53f8857220621ec3bd82cb281a1994809873d0e52288c0ea876b20321b3c19885b305e20594a6f943882db0d2480a809f06723fac0a58fdb007a35dc09b834d200a016424588d126f2171c27785032a8a3d9c80985ad02e23c4c1ab85430ae2226c4498897101625ac3f1808d11da05b47fc4171803e0164637848b013e0a8425c817109010dae31681e5105a201c877865b1596080a1abc191016d00560328499007a4f2c94884c725c208d411b887b10f220b487790c7017604cc1e987dd03ca09dc316862b0cb2195c39186db0b96232c204801509ca442a1a6c349202a0ce47f5814b1fb600f46ba8d71026e101422885d121fe216c42987b1218e0d34789849900ca1834b0880bb017a08d411b813307a61f7441d81e504ee18b4315854d02ee4fcca7f434d9aee0cea1a4c3391fd619bc0a58fdb007a35dc6ba8d71026e191424686390cce0cec66985c71e264014b08849900ca1144a28841d0c1a214c42b8235046e431c43e80bb017a4d4cb0b88d528910ce60a58fdb202e3fac1588f130672466475143399fd6405c1588f1300ca052c7ed833908a2401419f918d202a09dc7ed43399fd6405c1588f1300ca0ce47d990148673463480290171fd60ac4789806502963f6c19c833f852243048574339a02e3fac1588f1302963f6c1488818858f1504aa341718916016490c87330d2d052e7f582c7200a11440b88ea30126405412893851eea1794034917f0562405c150927905760f6c0a542078a7e081c29e4171858e401401f845106723fac80a81f11aea35c40b89017281e0ac41448f1282e30ce47f58251202a35dc09b833b1e26126416681708513019424c887910fa431c3e080bd01764ccc8f5828d051204cc48d4171858e40142288171098d0cee06882d882e318b402b82c7200a114401f84051aea35c443d887910fa43bc35390c70f82106c20e85c7041e29340f194111e26126403292e12c264f2c1ce8835002a02ec8f4828d05120d0431584df026205c43d34339803e027c24685e523c63fac128938522fe13e4aa8907a858f0b1c7f543378a920232163c9c5058d0c4e26382e590f620b40f442c79d460b9478982c7202e2bf468f901485cb0ac480b82c7a3da405413e82c7059b1a8c80c42c793821f3446391230e864062158c4bb00160ac416682c711ee4012163c2b1059a00fc22880d1058e12ec00582e5202a36aca6185c71fb622dc1288465149a0322172c0d1222651847ed8017057a079406482331f42171c8bf42b18cde12ec15882e52bb90ac625d800b092e23dc068900508a218cc15842e5814a0b3433784bb2bba02e4005884104fa4054167900508a246847b382e504ea3f6a172c2fb04f23fe2167c1372add0b3633784bb2bba002c4e082c994fe21ec16442cb8072171c2f1960b20090b2643b9018858f12ec005863305420abca378287221a401422882b1058e3f6c88990150fe24062163d10d200a11449089445103a405442b946100aa51c2158c405058e3f6c13b8273202a3fe4246911705624e6a163c40522aa444c80a827b1ff25364158c1ab1ece449c04642af818a577c713423f897218e47ba82a10d2e1ca417d8e34847b007c07c805d006908ee16582cd0f4508be6398c7f0f063202114c6f906920c0210bc1c10946066c8fa42078dea29520fac309279a4b941f986130a4a50ca0bbc62d03ca43fc42d88530f6220c40bb87a283bf12b49e7416d85020b6ca5a88c4828300fc20f413ba0b215f4795412f8692081c354411f882e024a08dc01f045208bc01a410f803e28b4a908770821707744ae410989de3a42079c953011900aea1a812f1381009e1408fe6803f00ac013801f047d025e2498e07251a10ea019d5bb10f100c64b6818c803f007c233846f099e042200fc01f0a5a00ca00fc3eb004e00c41ed801f012e0ffc1fe80f3027628941a3834f03be0de48234097803e009c04b82b7056a3d4c09d810b1691007e01380310e0e04ec3dd82d32b56007c8958108803f025c5128f53056e27fc40782b514962bb44bd801f06825004408892105ca29c437683b113ca420c1e489b4821727fc5768a4b144a203c4794031804e0ce200fc01f0062266a013c0330212042c013810f08ee119c2378031099e56b40b6823a804f1b9c0859129021e042c23c801f004e11bc20780f3077214cc29685270cfa0dac30886171b721a4404c81f1023e046c4f18961155e2a7c55580850cea396a08dc6ff0f0e0f1c543897515f62cc44fb82c90235047e55d8a93160625fc5018b39078e0b24381811b810a0cfc09a821b122208f2085c109012e11e4237811b00661c14373810f01e614b41698af91eba047c18c8317069a0d4c1ab836b0c221a440858fe705760364157411f8212) (ReplayFast.packedGroup 6 0x22409c8d191d9640321a4c28f0296124c2278349098a16cc78e82b120590d26033803d051e052c035840710f621e443e86a710be08ec3e094350e02103c78883491e35103e246814b089e0ac4068900d0166464c02a8f6e878f027c01e806b089e04dc89088eb279217cc43d887910fa08cc11b86a70f82022420783c719a63634aa293790c4214b4a348ca6878f19bc227849310be06fc09a90c7046617cc1e3900b091a335496f86391e222cfc20891c9050e1ca425a8477966e0aea207c8eb10f2431c23b840e88f31f7c2a494b888ef12ec8c68467a052002c9218f18882f402c6c38f191d322cfc92a96170fd1103e227849311d621e442f81bf00d621f43e08089026a431c43d86a722421c049e48407097608ec207800b2486499c3698f10881f0f1c80643b9905a442c0f4854902da3c3a11fc76722dd05b6476808c82a70f6c96e406782a605b41dc8067051e47b42f582510296103c20b823f0d4618742f989f9005508fe2f58251047d105e0a5828f23da103c2f582510c3a17ccaf78eac881f124c2278ea90bd6367c8158f6d0b66221a033c28f02a60ee40b6814b089e020c25d841701ca103c21a8467281e21e4863846f0072019a237d2431ce5119e2278ea91b16361c78c803905123a3c8154435987634da207ceab1b1e364c78d840f140a09f481444178bd60a3c128814b09760ac4aee840f205209f47a2802a881f365416743b982da054c0a58d511aaa3a6c1dc8f0b140a103c7f18cd312cd103e0b68e9b029635546a883b91e1600e40a9806b0926113c09b840f1fc21a7cb0d940e881f355cab743b982da3a6c0a9828f02960ac47f18cd31fc20ee401c844f12ce467a0b6c153051e052c0b689c51fc20ee4207441180d6431c42f934b28f650d20b8c13702e1103e6aa8d51091601ac22788eb10f2431c47b8f0b25c24954207803b22ba3d7a207d121043a113c9e4929106823ec20b6d18d02a705b4207900b069a05b4207900b02a63a841da814b089e1f1a207c15302da3f64147814b081e3f6422780830976104480684138d42403a208c5e522fe09449c295510c7207f40728f111a6e04b417d8df8881f09442f2823f9e8a44820b6c15302da08fa19cd22312b908fe14783b5029608fc8878339081b1a8c75643398c5a124c227840711d653ac43d840f254d08fe6c58d871d52538c317416d8672054c1da828f029619140b6844f010612ec11f840d00161a840348eac847f17948bf938504a218e40fe80e500d234dc15e8e7305f604b41e5951883fb3dd49c28251047e0a840fe440d8c8a3aac6c78d93079318bc1cbc5b320590ce60a983b5051e052c035844f1d360bbc0348fe105623f8c66a85f3286a025c4308a7f0d4e378c2b4841a8473498c814415386720a3c0a581530472402c1a6c6a3201d08e60a5828f0672054c11c869f24c508e60a5828f06720d34128815304720f241cb840c881f1a9c959910a872f1a8c12883c9007e015c0358493089e366c6cb8f1d05124d6ca348d41083a106c8c985c70c9a193ca7985691ee24da48d993510f7a20fc16b89ef20060e840d38396881b00fc249844f1b16361c78c828929c64d6a1e4c2a101a20af211cd02904371a8c8164153889e124c475887910be06fc863834d00d6101c25d825102a6402c10d900d0016189c97b8f1125c24954a758831052a04e40e485451002222c287421b9ad235bc4758879218e21ec41691210e02124c2278407026e0cec78881e922160a2492a8ff70a82152401d81bb011a47ec7b24153889e124c475887910be06fc43e87c12242015c0358407007e514497f87af2792171c1a081350436083c11c81e3102e36848f48152869b3f847ec834d07731a8c7f2434d892600fc22788eb22424f24a28887b110221e443e821b0b9a1a9c452885f0f824d940df87af1fca04d41a087430b661e7c1e38761254d0ce619c848d051e052c0ea8fd9092600fc322806b089e12ec1a685c725da1074429885d10ae431c42f87c310fa50d40df808b281a4d6c09a821b0b661ab40058b431e150d3601f8d551aa2124c22784bb21e23f8c00596011e162cfc14487d306e64d6a19cc28f0c8a052c19c81d5a3c612348b08251270a179431e81d486730ce47ec428f8296124c227834d051e0ee401e8e9d1fe20a0ca74947687733a747ea8ff129d200e422788eb233e23c443e8285032257d43e083b8851f0d340a583c91fe253a414743659abe027c09b84bb2a8a4c0a147c28f1aba356401e806b0926113c9e488eb002a08d411b887b10f221f4877885f060f1f040df8089026a079413b862d060e36b2147cd5d1ab200f40358493089e101ca07869f10f621e443e93c910be4bdc3e08235046e06fc044813521de20b413b921127aa499c0f4828f0e4e0d921fcd54520450f260a5834d079227147ea43c9889e12ec1e48fe91fe215f4a7694271e1a3fcc4cf8d411fdd0f2625d8fe91fe215f478694e9007e35746ac844f051223aa1e3d50d28a10d361a685e31abe122409b94f88773240c7f3434d82960d3474e8fe91aba356432294ef0c5d0ed601c803f1d410d368c6834d02960ed401e866f00d6124c2278fe9077221ec43c887d0d4e217c3e0841d286a06fc3d7808b11c604d411b881a877353bc26243b5a7423f521a6d18d069a3fa21bed1af10a5))) (q (ReplayFast.packedGroup 6 0x6ec43c85f32326431c7b08b3f29364aa4143896d259d07fe7f981ff10ee3fd20ffcff31fd6033c9228f0c801f231400781fe877313dc2b843979fee464c7b14385a52650321b9c877201d0cee06784bb01d6023419d91951fd6101c7f88fe70926342219dc08d019e3fac7868fe71fd215240ce844b1fea0c1e3a385b311824d4a170c5490b5a466c6cc87d2851f07047d7423fa282427a067c02b019e12ec1b582ae819f08fc067910c847f05c425d8fe91c1608ee24695c083ef117c68441bfa32a3fc20bbd195205105c60158e188297112c7f440cf8056033c70c413584b61cfa045c80d12f90226ae18c4880cf18cc2a4835f14a20c52015c17100ce00f4147814b00d6124c227808b026a05dc0fb823b05064b540159477236223bc3e287c90be61a8c11987c101120534227849310be06fc28585ab026e187429b932f1e3a1764208823f28d108ee2278cf319de39cc206801483ef052c0338171026a19bc01e806b0926113c20380b903ee0a0c96a802b23621f343e287c90e0208d411b87b110be08ec18341f78296019c0b8808b007a07c432289671d5a113c35184cb0e864f24890887b046617cc416865d0c39072675081f7284d05de01e844f03920b84249844f02ed0b862498ea10ba21034a2841c98c8a0cea0bbc2ef069a51da09cc28305023a7a09ac08b02e2019c0a5844f02ee072409a844f05c2503c6798cef027104d601e8493089e04d475541c99e360b84739417781160dca09ac283043651da045c13502e2019c0a5806b0926101c1c28177011623b44b1808d035a0e5c337806b0926113c20381c9281a0f1c4648f6a839300f4035840703910e5e4648ef0811705dc1cb808b0771072643c823b10f2072442f87012869022e337844f0116132ca0683c7204d022e01e806b080e21e411d808a878f113c09b84cb013e3674aa243b98cde027c22781371aca359c6b081c92b8d0e5e0bb866f089e3454787808b1a36027c09b940d2a8a3c5a0bbc03d0926113c0bb8f110ba24ab4a2841778cde113c0bb803d0926113ca1385d11a82267ca2886a3204d05de6b68d69039205da1c2c28f026a0dae09b829485631c24abb4295a822005c25c80d105b202cc235933482ef132c807413582e2019c01e814b00d6124c227840702ee09dc15894c30d3e503c2fa8eb92792448443d887910fa1b6c2e58235046e1c0442f87c1037e022409a836b25c2088c11d829509c61c821b5c69f0926101c1dc8f108563113c6c78d931e36086c00a417782e2019c01e828f029601ac249844f080e0ac40bb88f72019022e13b803d00d6124c227840710f621e443e910b06d6217c3e085450a8e173ca1a8385011505de13b854d02ee400404681ab22010b1643082c510cd07de6a0899f1d4d05c60b88067029607dc754803d0676124c22794e311dd0cee0f8896683ef05c419d8cd3051e019c0a5808309760dcc07283970bc604dc0fb8d952add0e5e01e8493089e3c6c739827528ee1a8478e437380ce00f4147814b0926113c25d82b12bba09d41cb88ee86770a3c0b8806702960cec337803d03e2124c227808309760f1c07283731c120f4c2e3841d1ada35a40e483c909890f4e31c803d00d6113c8bf91c9025a1ef40458233057a1a3430e43c78c7201ac249844f09760a8425c8cd524f24cd42f98609286a2184433886314fe1a9c3e1887d011602242628233029a0aec1e386650b8e10741e4d60f201d0f1e1ed84b9054204dc39493ff0ee20ce41fb83c71056378c75091931d050f1e394915b024e06d44b68cd6867705c4033828f0296113c04184bb067603941b983c7007a113c70481f70b8e10748cc8ea083ef00f4035844f0cca0f248d787bd011608cc15e82c3050e1b549a587d510c650d433a8b7b03ee2e8a1e4c03d27922dd40fb8ba0878f3aac034900c86e739cc0348f10867705c4147814b09760ac4aee8d8f1b260f248064293807a21ec43c887d0d4e1f0420e841b011607cc8f442399e963c5a10ec273067d04e601e8493089e101c43d8879218e217c8d78b3f24aa50d40df93c9052619ec14a8139046e20d4546847882e3027c033828f0296113c09b833b047219bc6698d8d1b16361c0b88f19039250341fc41c9807a01ac249844f080e21ec43c887d218e217c3e08b3f24aa50d40df808b043a0f4c09c82370fbe20dc40088bd0bf616ec41a931f0a9207220b8ccd31b1a05c211cc33b02960a3c03383c7231a08e21a4c27312f90cee0a5828f00ce124c227834906e60cec2078f191b1600f40358493089e21ec43c887d0d4e431c42f87c1167e4954a1a81bf0116022410e8139046e105a19dcd8d026e0cea207d4e309890dce33783c7013e00f4249844f026e123496f90f10c72171c207837308ee25bc2624477803e01ac227887910fa472420887c108e212d43458729011608cc23b440f807a01ac249844f083a4bb4429885d10ae217c3e1887d286a06fc95d808a86e735bc19d8f108693052c1478067078e08e4033803d051e052c0358493089e0d2404587bf0f7a1f0435390c710be21f420784c509be2d0c1b98f1089bf403478d841d2932106a1a4c067007a052c0358493089e08dc1a484df098a16cc816833f0522206480744df80d6124c227840710f621e443e86a7218e217c11d87c1167e49549219435037e) (q (ReplayFast.packedGroup 6 0x12ec1e48abe838f12ec24983c911dd04ce31c844b096a3ab48e485b310f2381a04bc0670056025c089c113026605462258a1e8267112c249802b1c3609fca3a88fc8227385c7eb80c5034a3eb47854097801e019c74f8e9b001e00ac6ee810302c6025a067c0c51ce6012c22584931a3a514443c85c710be1c9412e8f44812f012c6ee80c51ce601b47548273067e3aac067844b04ba30945da834102a21fb440a88d91f221a942d98096819f18e422584931a3a514443c80b38b8e45fc8e440679faa019c0a58fe704e62dba033c00f02e23f54015814b097603a47f3827300ce12ec074806f009e03e409b81631d5e02cc12f8191239902ce00f806f009e028407c803502d602e408181631d5e2ed412f824b02a207bc3f486bf0d6e1ffc5619133182e4d9c09984ef1a8a071a033c06f011a11fc0da835f00ce2f3c1b7884917da3fca045c62d04e6022a018c54d1fc5009e38a919a801f003c8868031009a003c09b80cf016635dc013825d24b20fd41614027801e00c406780b3004e12640269461202a3fe43a69005080a342413d808d16f23e947b384f716e21bc428486c5080102ce0078031009a033ca308027022620f4afc80b303561194234808d0a9207548058f6500da101c24c910b199e1f4c7ec81e9167d075614782e10896152420384990c5a442c893887b09963dc2089c113001e00c406781d51ade013409b825d067749640ffc29f057907560078031004e033c0ff804d28c207540598fa508ca11a41b2833b08963ff42b78f6286cb112c421839706771d3413d89d283ff003c0188027019e044c0ea808d051e152420384991a12442c7fe87d307f22cfc7eb81e9850e093c15e41d5809a0754225804d28c202cc7d2846508d23db4170899f23250756a308fff08960234af28549060e40aa089c00f006201340679461004e07548029015202e10140f4883d2bf23d9c0c881ab09ee012404692f701e21f8412e8c63022507a6202800f00620134a3090151aee04dc7fc81e904ba1ecc92c93291ece068c4d290130aa6074c0c783d507ba0ae20f4cff9080a003c018804d28c2405401384991a1202320eac04d28c2075441e95f9016606ac2328469011a15240f4900d03fe0c4e43d837283d30234203844b051e0b8414b902503d23dba170c44b1eda408c0f4c84323250756026946103aa3fdc80581e920190756026946108960754170816d200215347f1895b22a90b8622584bb08ce1f4c35391931f4a3db20eac44b009a51842038499011a075414b82cf9a12400214bd17b281d0756046844b1ffe1d743d98f6c819f3fac06781d5004e00c42078fe8819f3fac0678fe91fce0f4c7f841d5819e0f1c7f840cf801e480c0184027801e44340678f130062003c0ea883d2bf206ac013808c83ab3c44225804d28c23c642498f0f255a0c4a018c00f019e00ac70f910d1be207547138e1d089600c441e8dff06ca464a018cdf11c3600c42088e2483ab075470e80591c320a5ca3082cf1c49075624c844b1c320a5c0188e2528c200dc02a8dff09ee464c1be92fe801f00ac00780db1c3e033c6f881d5052f101c0368cdd013e04dc14b8e250c5a0b84713833b1c3a23b40469175082d0cee1708e27052e389419d8e17089609441b291931bfe06b420cd351083230da170c2971c4a05b46a1844f0896385c6ff8c271c390a5e203806d0932337404f8137091a2c7c6ff844f1c4e43c42e384771c3a23b44b18297011a06441708e2288ef0d94827444fa4861f4c35392670a92023447695af1c39075600780db0056387c0678df11c36075471280311c3a0b3c713874d19ba027c09b827b0c5a23442e395450cb6388ca0288be882f551471142cf9c3607a634f9243109607a2018ce1b080e126422582cf1c4e0cec70b8d09011a0d948c98dff034e03e48f0846508d211ac018812c8677112ca1383f906750b3e225816c83ab003c06d802b03aa337416741d5801e036c0158e1f019e387420881d51c4d1046225848d1be243c42e38365232610746ff80371d9a28ec04681910a920c1c71443658896350419dc99f1c45075600780db0056387c0678df124860a4431987d303aa43bc6968e1682db490c949940e801f033c25d80eb013e04dc0078feb1abe3c34203806d06760d947f8840f1fd205b431691752a8a3fba0b6c40f02da3fa2207c3651fe2103c046862d29d2112c24984071a3a53ac43d88791fde1a9c8638553232649546688f60881f112c1b28ff10926101c2a4910b10f6132c7fa43f988963504a1343659abe013404f8137163e28ec7b081ab1fea02342d992eb1fde0d946018fe886cb112ca8f433b819e3c347f58ff306763fc41e389c51a863f5219dc493163e46547b08fe909ee012422592ff06fa106a0ffd00b04464032013cf111de23c74225957a801f033c25d80eb06763fac7f381ff1fe21d341fc848b001e3fcc4e28a0906ca4de47ea85c709de009cae285771136225c40587e322be30a47b0400f89163f9c3a6869f0c4e271450493791faa171c2778027144e195445f88c322be532c4048f610abe003a1fccfe7019e12ec075833b03fe3fc47f58fe907a753a41728d1c878f3fac7f4844b019e3c340368fb31fe507fe8ca801f091a033c7868feb00da12ec7f4844b03fe18e48f893031fde558c7038097133e) (ReplayFast.packedGroup 6 0x12ec157804b058e033c2f58d9f02e6347c8168f6f0c5a09f40cfc6a3077905ce78d8f1d04fa019a067c2c70096033c0ea919500de00ac25d82af033e01b424984072a620df402192d50f9a1f140f2862d0f62431c3d1826f10624954077817306ba15040dd838b831e02321becd1f1fc5067e78d819f1e150b1e02580cf03aa46542499029058e17ac6cf902b1a563db2163c04b019e4654037802b09760abc78c806d20520b1c0ea43738b662d9a163cfe12a620cfa0eac00f1d5601bc01584bb055e11bc75690c710f221da067c06f005612ec157800f1bba37c471380e5019e347c71240cf80da00ac0078ddd00de012c21a8e1704ea0cfa037c06f1e1a07540158e19009646547f884bb001e03a40678fd500860a0ca7794e9157d00668ca84890c72178c87b8dff0856198c27781a1190e006439e8e23058e15d21b7c2670ab105b602180411ebd01be0158e1900de012c029813702da12e46af81d506de169c12b85eb03ce27a4a9b84ef141250bc292852f1ec2321c2348bed07ce242a1b7c36f03aa124c7ea92d514fe21eca7794e909910dbe0b680a103aa012c01581371c32357c7f880531806312c9048fef02df13bc6438f6082db07540b7816d1e1a0d9668f8ff2803f007c236434d803e3eaa1a0c01f08050c4e00f914685c7007c5444149803e052210fc01f043d0b8600f90fa840b007c102428f803e1a2a133c01f0e59097e00f91fe8393007c87441bf803e120201ac01f006905be0b68ff30056075470c806f033e3f54313869f092654dc7b08041276618a413e816e833f189c34f804305064b544c887c514fe518ca65416f932258843e2416d809600ac0df8e1882a3066c046413383722d72067c5eb04ae57a2047cead00cf565c04788768097124c015804b00ce04cc8878e1d018a3c44067910f10f6124c0a840cf84fa29fc06790931ec905464b7834d099104ce02580671fd209f432284bb0afa1abc78640cf82de2c8c04640678096003c01584bb1bba1fbc7508e9d0266033c0338ead0d46093c02884bb0c8a382c739806d19ea04dc970828705760fd41fb8aeb295250ba099c00f009612ec3f78ea10056377474e8e9f00ce033c13d862d049e19147058e731d5a3a7c3228493080e1a8c3a28659117e231c42f883111021c949aa8541098632242f9850b0b563a9c25a862119662a642cf40cf80ce12ec75086451c1639cc0e48e9a80cf3a840338eaa8167093c02890d30f6602740128f9b1499019e25d86451c1605b4739404b805612ec02580b300ce097c80540678166012c033802b026e033c6b78e1d0266403412e81511fb201449c28a950bca0ecc1218a4d05760a7ca1741518056033c70e80b300ce012c0628f1104ba01b425d8493080e003c09b804302a23d94afd862923ea1f140dd90c7167e0a1c15d900f0b6609d48c780ef01e202340b890090b6e150cacc8c8717ae099c08383b1074e31b20b8c55317a6351a0a8c04304ba03147888d6f1d5e01c4039827501521f148638b3f050e0aec1fa82e28297466c0464133818a3c4446b80c51e2229fc0998fd905f618a47b24133a1de4712067c04b089602cc0338a1f089600ac1478069089618e48d08dff008a335415084b90be61a5c3af887f1c464ee4a3a808d1c0e221423a40b38096003c0158e1902963fa48d08f61009e058ca778e0710f629fc35392fb272206444fe80f28097003c754800f005637740ea80c51ce63a8425d87ef0926012c74d819f1d06012427b919325fe267c048817080970314739804b019e02447558639026650ac7538e07133e21e4059841c81231a847564067801e00ac03380911d4238748058ff71fd203141278f1102a240347fb8279034a02ac3e290c7167e0a1c60985e5270a0f2c8bf927882a3031478881a504f24644921411394fe0c4a048c067001e00ac25d81130122054412fce251c16273a0a8c15104bd0a3e225802b09760abc034425f8056386c25d81a51f5a37c40fe82ae81233864048844b04bd024625d8257012203a49e8425fa3423d82089c067001e3aa40ea800f005637740898b871d5603147398e83105613dc2258d4502663a9a0fcd2b123dd07560078e9c8227044c0cfc02b001e067c6ee41c7804a338a0cfc24f2a0904fe0c88d988227003c0158ddd0976044c07495bc822700ac0078ddd012301bca9b4067822602440158e1d018a3c440078ea11fee3f64033819f2286124c5e8806d23ea06ec3e591030f9a21147b282db04fe06e40e3813f0982403c3a3931129160e84804808d06ba4bc2089c09100ce003c01581d50056044a0eacddd1d52075474d41e984e642ba0eac0c51ce63a0c2258493105613dc8c98d171a8a214c8d781719d4e04cc755409181223fa209fc4bb07922d9a048c067001e07547ea817103725204225813725f6474c286838b14fe21ec70385ab09de171c5ac813f13b22f941fe81f917e22f2c3ce80910e3a3dc20eace9f1d06112c41584f72326216488189551d59025e065807707ce0772033c0670926101c007802b012e3a846b68d691c3a3f648058ff7018a010c13f81a51e22450c03687c50f9647d4863910303762cfc14381c7067e463c80681d5098207a48048543280a589498885710c6e18d43a586a509c255320f4cff7096a49e4807896d0e8e204ca45808c83ab)))) (q (q (ReplayFast.packedGroup 6 0x2b45f48bd100860104284440f88da3fec2fa846d1ff6101c036840f00da11b47fd8407033238c4013904d2b3a3e5a013c02712d6000c8c345f59cf638c473d8f411df6152c2fa440f9d6e3b84746854b081d183eacf85c30c3517ee38b853a8bf30eb426d90f088af11c46a98696858b3f442cf413184ea0b14226803900d6101c9a68a8526761f2411b84f10f82215c3d7877b03e61eac0988e990fd2115c89288e3242517d61af8c3c8be334e469a86ce833f01c40cf45dfa69a401a0add0c724aa06ec59f828700da127c42f8639096a1a5493c85f30c121dac21f88e70a16056a2eec543264616bc7fa45d983422dfc8df873d0a8246142ba4581889a16022eac4f725be43c439e85c7183d173e30487108b9b11b47f645cb88ea02322e4c46d1fb91716ace808c8b7711b47b445b992da49e22d2c5432035084e362821289d313a40df458981f206a40954585814603e401a4581a39254222bdd4290d29065603581948adf028c91c81be8adb00fc552841c860b028c07c8a5f00be0bcc1828e390bbe4bba2aed33b0ad223f21b1c4b506c5156627d842889db4abc34b430585ba42645f742f592da2caa04cc2571826176c2f2830500a22a549c28a4d23664ac417a874f01321b3c295853109d90936126935082b7056c198454da50a39c22a3c767025915162a4950e8a27179452643c98c7a0f22287c5dd084d005669980148a1338048ca8f7c88ef16b42a1847689cb50c434a4249896e092412d833889c74c7c5e444e1a206525226fc62d0aba448a262c6a30b622afa261c7c50c51124e1ae80ef2b5112060d2931088f345bc4af8be727022c2a23bc4890bc62dfc8e3842688df45bc87b446d8862003a233c0db116d113e3b58696886b150c2d688c1275d10663ac8b5e882f068c7ff441180da2f82207c047032910365a58852832b065407881e506be1eac3fb8a32804f01b40134403a47a5032200c62d22e90fe60d6896287a71d5c1d6c4b507590f262a881be878f32bc7fa43bd8b8e0b5c9b443b3835a0e5a1d8caeb285d0eb62a88641037d0e5e12884188717442445f926f2ab90df60b180f903522632166c0db035657e2164c0db0f650b1e41485a4855f0a04496426f85420ac210cc4b5266e26ba0bac4b50c72097491d9255167e06ec14392790d2a0aec3b58609019e48bc0b6c01b2501033e6a381710371006625a8267003101be26d918a809718042e2402b874e062200cc4b5266a43d40df400f8032033c80a806f200a00640158e1f001e3a8c02580c51e2612640ba8f67008206840b641758056006470f804b04ba003c75180c51e2612646cf81631d5e17ac0118fdb131a010c0c8816d86e64062037c019001e3a8c80a827d059a003c00c8ea3005601bc70f40cf803200ac70f804b001e3a8c0628137232a401403480cf02da05d42609019003200ac70f9195200a003c751804b018a3c4c09b80cf02da4d3453f887b0f96440c24c82191ece47740d085c7147e50e210cd195200a05b49a687c5218e09740628f131aee013c0b18eaf0046018c03880bd01760a1c0dd819f2026466ca47808d1ff206a449a91fb02460eb4a43419f8c7212d451192790d2a1d9c3b5860109b61b3c38b821882eb00640158e1f232a40140078ea300df012c0628f13008a01ba0b6c25d1aee09d47ed8051270a3dd42f28a4d048654dca178a2f053e0aea067c0190056387c02580c51e26003c751804504ba12646bb8137202e033c7b38eaf00c601cc1d4871b20322bac35088770b6621e45b390c7032206940cd80bb1ff202340dd83671269033e00c800f1d460b24314406f93422afa025c0191fd5007e3a792de803301bc025801904ba007c2f586230bd6257c12e82ae803f01bc067804b003209bc00f9195018a124c2039531058e05b405487cd0f8a1ec4863819f03ca18b4315883106ba15041be806d24aa1e8c0dd817501de0e2a1bec4931de2068478e83738d460dca0cfcf5f0c5a067c7f242c7a32a54c412e932f018a014c6cf915f0a06058c75785c708ca008c0388073131a04a40c882d701561f343e288c710160b1c0219200858f431c7858b3f0c5a0a1ca02865b1fbe1d3429a8fd6803f01bc067804b003209bc00791951fc2010c0628f1900da09749978407026e54c40f280a90f9a1f1440590c70f46495459f80ef03760a1c1638f6d01e2023400f8be70312063c0dc83a705750b1e0298d9f0a06058c2e3857a803300ac02580cf003247b4712826f092617ac6cf94751c5237fc35193b28033012c137802b1c2e006406741d583760e4a00cc0430926101c0f2827501521f343e287cb0f62440c00c862d1b5a18ac418835d0a820a1c1638df100da075407787a2858f50142a48e232912023200cce2524120062137c06f0096003c0158ddd04ba09bc2f5895f0c460abe2988a4d13d109be007804b0056033c0378ddd1d36465475480c51ce601b467a8493080e04dc4b381e504de3a0c0238ccf011a007c2e38be7081a18b40f2806d080e195c2fc88bf01de075200fc05318de0974504895f0c3a188c232850109f6182430085c30e361b3c00f833105361da434b426fa32a3aa431680c51ce609742498d9f22be3abc2e384690046075445f840d0cad075620390c7221220c492a826f0a9206ec0b9c35d0715033e0ea806f0056) (q (ReplayFast.packedGroup 6 0x31242178f7a852750dca0d9042846b025422882350526503443c90c704b246dc1438f7b1e150a4ea0d9032846b0fbc4c04095812a13b400783d3046a37d424c84b1052616b42a191b70c0e0a1c624875f10a2018c2788bf48527506c71e40958876003c25880950b5a150c3038c490ebe125413a89c10f8a21d41494095887613b400794370b4a46dc143809508a24684a0d8f171b0a20649f145a5a8364022284c59d0891141e285858a887710ec276c259001d10ee00784b1026e18e411a85070a1250dc303843b129613b43038ceb194a171c42891e5234e1862284c50928363b0a284d4370876071467f8cfb0079141e1e9800f0962375c24c91b70c0e0a1c624875f283621446f4806317ea16b42a184f1a696142c9644235846a003a276d41b1cf908d62588639266a04dc4d48607046a21420f9c85100fa07ca21dce770876506c768443b80ca126425886390b5a150c4d48607050e312405e842f8ebe1f5c45182938b16142c5fa423783464c4211ac29f266207ce8fc90a50e3639920e2c1c10b5a53c20e1c5b305264d6a01ec451080a00f403285ad281a53c443d887d0526070c0e286a70f82493c20e933309e208dc11a81f3251d104640180c6881f465482a43fba48e003a1e9d24705e9002600491f48797013c2c2433d8b86112217ac00f03fb006480840cf89ee033c8ee41b7809a05f20cfd04f11320ee20cac4f7183d05d60d0804a82b709d478f41318b5a150c52093ae8133125424c8f3a809716bc2a1930480531e0c60640278dee188a00cc0270b9a35ec14a846d1e2a009c669846d00522c7c8038027091a173496f809f21e21bbc6bd86390bae006439e923b08da02640c88a3b006e38842268f6909ee406c65190208053334c2369007004e123487885d725be1bbc6bd804b1d9a02640c8802923de155c2aa93370d9d0266013848d25be027c87886ef1af618e42eb801908da3da42d285d48097009c24685cd25be027c87886ef1af618e42eb80190b8e48ec02587d30d4e22cc83b846d1c41009e2e6846d004e04c404c81fd1cf5026623685cd004e47b40988ecf1af618e42f2917f02b60bec74685810132379a0adc13108da18e401385cd04a24e14aa885e5149a45fc7ba80b923da3b3c0ad8de701ca113469b929f025a524c1ed83fa8263173401381311af60bec69b81fd01320392098c131004e17348f6846d0bca4e147ba8251149a55440fe81b702b727a4757922a826304c425a846d1ff6173401391ed0c7217949c28251034a401c97d87c50c46431c1e584ec8263009c2368ffb0b9a47b42f2825122fe4ac48d981310f8a431c0259255167e06ec14385b9031d04c613c85de819f4eb42bb404785d2531a013c047004e11b42e6819f0262033c7ee413199a60cf2067c66f08da04c4710402788da173431c802702b60bd43e290c71af602e40ca84b50aa6495459f817503760a1c07291fb057e0af409a8695019e0fd407e90b485eb4f1c7ee41758c7212d499a855324aa33440ba41958b9a334c23682f5200e02e4218819485eb1734669846d04ba0cf417a8fdc867b11b480342f585ea1f4c53f93c685eb173431c846d24aa2cfc0dd82870576115c1fa91fb1ed247742e3917f0cca4b7493c415b8b9a18e40138cd31af611b40ad82f5096a4cd40cf81b70542335493c86090ed609249bd833885eb1734669846d05ea06dc15084b924f2401c23680450b961f243e088571c424ce422682330ef60aec2e383db25ba199217ac5cd08da067a0adc5cd0c72009c6698d7b08da02e424f806d0b92010c2e587c50f96431c42f910324aa2cfc143804b03760ac425a869524f217cc30486010ece1dac21f850b02b6039415e86130cca4ac439e87510b421b3c2d58a23291616ec7de85811c21056e12e922f05760fdc996932b0661012e92a851108da406a013c027008f11b47524027804e35ec023863916fe178c244915d21ee06e4215801b003a47bc0258557266e45ba023c46d008e009c2e682f502b6067c0db415b854207440ad42f588da3fec13c846d008e17340cf81b719aa17cc17a806b1c410bd62368ffb034a17d43e591030f8a406c42f849b08763fec0d293112116113471041b79e6a19e46fd419f818a3c52023c02708da18e40238e3116fe178c2448ffb034a028c322915d0a1206e421587cb0036440c8f78f6908e21762023c46d1ff6009c0d28e310bea1f148639255167e06ec143815b008d0656034844d0679056e25a855305ea49e2023c46d200e406c236948f2041009e046846d1d4a173401384b508da3fec55681b5008e38c40ad862f1e29056e2368e311ff618e405c815b091246542f18b7f00ba039421789090a0e0f4a0adc639096a4cd46bd846d0bea1f14803815b2a764ef4143819f1c41009e0da846d1d4a11b47fd8aad0b9a38c40138f15054212e430b402788da009c80d40478b9a11b47fd8407036e3adc7468411008e03142a481951bcd06de2e68e63081e12d40db846d1ff6191471885090f8a43142e2861b0c5f0a8430bd27914da185a2e2c46d080e01b47ee85c51ed1186e6b18efa881f398c0db85cd08da103c15084b924f229b4752846d1ff638c430bc35f179d17d69a680ad008641020adc639096a4cd46bd846d02b64724710844d200d10462038eb71d1a104473d4509a69a) (ReplayFast.packedGroup 6 0x32546229183276e320c1318c60836f56fc3b68733037d062e440887911a621d4342413f889600642db813f031606dc13f80190b223fca13fc4950b62003c30b86c2836f16c48068ea10ec212346748cc2831716c435a827f0ec2330c37a87070ee6460ca5d876d124a4edc1f38c8b0e6633046108381194e11440c58e9d1e1a3f9c70c81b70a21062e9c28c21026e329c22883690a22062c18081ab2476386a13fcff30b622c34755923b1c4e00fc22884e304fe18942e386548d6b16c409b900d0ec2330c3838773230652ec3b6892507ce1ccc610861b270a0c042468ce8827f112c00c86a1027e1ad47f986a10b621254361ceab091a0344a3080b500aa06443758f6e8d6b1a84806413f8d4240347f986a10b6210146c784951d56364c78d848d2476150ca39803d26b63f8c43d813f23c5185e2648507896601ec3b084950b62141a2c8c761092a16c4007807b09661324283c8790a0e4ec443a82870be628042c88448889716c400c85b708961d843508cc30ee6460ca5d876d124a4edc1f386171402003a30bc5b10d421d8466183e718421ccc38380a5026e1c0c9c283010c2e14444c08369a88637c2180c6c30d6a0c5c0c59557292203e4180836888970064225900d1fe6031402285b10dfe51fc2d890010a861d1c8b446ff892a389c37c86ff05f609d47f1444b8b6e02942d8801908964034380870381d22e6a380c0191302003c3808e26889700648068ff3130201a42259473202e1c0603a825d1d5e1bfeae88f6e8dfb19647fd46fbab76224a283c4b300f61a842d884a10ec2220443c93b111a621d42f98b090892118428346f988a223f237accc32976323a376c19126211bae2a18dca8dd33764743806504391b9e86489c08cb31d1c32c46e3a6ee441424046df894a07044e488a701811b6e25290c71a5e5662369d343114e2722365d0c7106219cc53346c78c661ade93a8ae0871b331c1c686b70f361e2466546b7871a331c64d8781192d10be21785cc8883145c22044f1994e32343c38caa805330240148bf6889f32c465a877719650bd62788849014606fa152c4b9054a113a00cc01905e91abe67e8e3e8d5b11c49fc445788f6115a079c0a501e519de1bc891e87331c1c1cc460d88a21832190c3210ced16ce32085b2847b028c11e468589421a1229ac4b50a691a964938c468d07125c341468d80b61b2a345c05112b519f620291268cf709dc4ed46778656521233ac70d2a7919b62a88e508cd70cb433540998132423c2518f388cd70ca415382b08cbb18542bd40898c72022232cc1a522d1195e27e91b48cab123433343dd920a0f74349464d801e404231bc76b07d1147e2db85df172505260a4851e80330064a0d84b10c72181c0444019a70a006231ac7510df5177eb0685de8c5f144478a461ba012185e2888f1086d31d3c1b483ba8b8b32fc2e28cc08bf300fc02480451bb117d633085cc8bbf51a481045d9974a2ea43bb8ba68bab2e245cd8787173d17368fc92530661172600d8cde8b8b1ddc66143e387c617143cc8787175517165d28783175116ee46e85bb198a1e6464945bb8f261e443c58c908b730f9c087438798ae30d41c38c3e8b671544a69459b8a0a049a217c70b28c90f8e5c58b8d0efe2e3a1e9d55706da0f4a1e1cbc1175e2ffc5fc83910df90eb61f383e30d2d0e663788e4e872b2fac0c4438987122f7c5db8bce87232ff45f8879917fd0e36663911b197e1e0c64743838a3216a2149c293109e1e3c63a8383190909161228ca119921df43c58c9e86f70dec1c88c7b071a324a1c8c399072a31c21bdcc3518ae0e4462241f983f2199204ac29f01290a4e1f58ccd109d08ae5c08b7307320e0c5ce88db1705025693c83db057500661d680190456370c04a848d05262c7c7c990f125be334c21790950b8e1cf483e908f0b5e30aa149c3c3075a3fec1158019012a1234669829306f63b3483e908f1f26150c0d185d487870eb411580191b86025414a905c86f708ac1d680191f863ce47fd904904e60d7c04a848d25be0a4c88e908f03b6144460a4235846a0c5c1ea912f078508d61e083bf068e44ba115c0950962181c31c894b266a166c04f848d23be08d41bd807b0455166e6bd81f289e31ce41b8443b89de4de21d6c137012a0eb4217c48d0c72027c25a81bf0a9e4cd42fc43ad801e10bc04a4293891a18e404f84b5037e0eb4149403d838a00f2217c09f091a477c1f7c4b10c72181c9fc43d392da2af41b843cf834637fa115c09f091a477c2588639236e181c1bd822b0af50dee258860718921124399859a8527199c8ac948684ff24e4a2885ad0b6612647a6424783464c1211ac4b10c72027c24691df0aa64ff20fec3e725b902560fe80951fb907f611a809503f908d612c84b10c72181c4a591b704fe08d404a8d0d096218e4303894b266a07ca11ac259046a091c25886390c0e252c8db827f8b460a9a123cd7b096218e4303894b266a214499891f9214a4e7c1234235812a3fec8db828707a6096411a93770f8a431c71d8f2900ca02f4251941b20c908d604a8ffb04fe12c431c86071296312499a91b707a635ec4b6823510a2188438d91f8846b096c15983cf24422da45b5837b16d902561e980951c2e025474d800f012a08d412c82930a8616b424a84b1236e50dc30382871e46))) (q (ReplayFast.packedGroup 6 0x1ac400743d98826122c25d8d7b0f0a0f642d2915d1edd0f66007816b00b2122c04f819701e224342d28d95204a12bc28c88e111a24de49ec807d09f618445858fcd0aa21cac39885a903b240b41ec82448b4b169400747859e36003c25d8d7b0b4b12c402c86070cc207cc637894a882712ec6bd8413011a169400747839e7e006479e45a580b21ac498b90288827023425d8d7b0826271400785a5091645747b786b1a8361ac22d2c00f0b4a1d3446885c70d62022c7f145a5891612bc3a688d126f219842e3850109f6022c12f8fe2882712ec6bd88ed0826003c47686b12001104e23680590916104c83c8db7039331bc0e444138aa6122c04f84af26f2198428084fb14364002089c1131c3909fe2a4863323e609cc3d8845f1065044e2d28113082609fc3c0c0d1001e1df6896875d896601ec28e851908211a062469461016a01540d9427f84fe16920bfc549092e18cca7d87d30fea20d4008817e88271d7413f80d1092e003c805807b0ec61234889863320c60a1c05a8fd9201206ac0f285431fee09cc48b90d484ff104c788863329f60a443ec90c711a621e424b8681115e4ebc2f9827f27b2003a3aec4bb0d3e1d74068800b0efa1e043c1887b275e003c92090088f0720b487782af215241c23c0c77d01a21a7c7ec800f1fee49c403d874d0322418c21a90088efb034434f8627115206ac9388fd9201209dc48b84e2867f09dc19f475d9e220194148869f26961f6486388d310f2536c9d785f3001e4f64804475188d248c22d2c5a51c391ac625886610ef516962d2900d09761d722d2d00d097635ec08986b10ea23c44032862d04ee1694804877d0c36076c04689bf22e91df66b7800f0ef7181c258885103e6008c14f83dd12961a4c23d93748b4b003c2bc85a48ea312ec6bd87508eef506c00747518ea2003a3aec01920151d4680685671fb107de13d81f68e8f065c0bd46b181a240349e9800e8a13238428c8553004616a41f0818e8227044c75042fb8542280403d84b90c0e1424349411382263872165c043104a4f12089c2fb0596044c4e082751fb116763a093f30816102435842cb89761d1c7ec900b05060b2c96a42fb85f612ec6bd859d1d411bf6313869f1311167670e86fd0b3a12ec3a3803908da403472285671e664204ac790848b3b167437ecff7034a1d422cec4bb201a006425c82a11c8a003c7fb900b00f6280430386fd08921a4c2ce90088e9709446098d211ee91aae34f92d685f71d2c7508e1d05e600e435582fb26d2402c2e3827d25111aae01c84bb201a0064805827d05962bba27cc4f90d551d2e3a58ea08acf09442b3474b8e96402c70e8f6504fa424c165ca7f10f60b2c807474b8e9657ec70e87518226378a39cc739037d1d2e25d87478032403237ac6f523f51d163a685d124ae1cfc42d846129491cfe98592568e5b154c951472796961f149f44725a0c235348174723892e3cba1b0c49506c11c769d388528b6316c438e44538e9e19a21b6c36d2ba50d1622983448e43126424a8e7c8e3b062c2644715a70e413a1c9c75905ba1d4a004cdb50de255fa001c19b0726000c0044711893247d2387c2572269166e17b859a8e1b15242a18fc486c312641b047038e063c32383d3a9110a4b52381c39d1a9d1a3e8a980750d1d1c0624d8b4a888f1c2422346ff84fa1bf62a185ad05e11bd691f943f293d1bae2e88fe289cf14fc273853c8d8f18b495244e789ce0522325c7c50f965664881864b261d1a3e34795290a4a282423284428d8744b4a8e8a008d6b189c27142f1834a4ed4178468f9fa61194029926b08591a1649f8a8c8cef1a541d691448c2f11ac2bd460da9961f14849446f8c0e399430c82330b8e18321c0c287135109fe80484511c4507ee09f830103f636bc52f956e84c718ec31e846e83f716bc180813f0bc600641c086650c2e1d84244915704fe18f457e81fb26de23dc8ad88ed04c507ee2f18cbd0caa38d47188c7d03f63ada32aca5f0bc644dc317c7090e0a186230bca5f00323744ab745918bc643dc29691710e121862225c677207a3b221c0d5bf124a2dfa180c301027e16c42db8b0d22ae18942714301827e006423686a1026e455cab784730cc2373209fc301027e3fba0bcc27902f10da601f845128a10c06180923b0b6e177c09f8019204a406c8048e230d42114465343018bbe04fc00c8ea7204a406c8048045092e1a8426493b316ce21ec7b5830125d2003a180c6a7080a406c00c9025092e388c92785632379098e31781db184504fe09f8263200d09fe6748c5884c73fb42db85df0032407c3b082630dea330c8c18925191633041c08ffb270a09fc7ee8c5504ea3a92131c5430bbe101400c901f0942098c91d827f1ff60da4068830086d31234a3080b500aa06446e58f688603388478a80650e8e150c00c901f0da61b6c04688931d9a27840d18f6884ff48ec710848d0a86101400c901f09422c7c7b486eb03224e6c06886c71e29098e2a185df1d4a011437e8ea50032407c2a185b70bbe1d8413f830104c61e4c02280192b7245a47b4819105f61a3c7ee827518b10c0680f800b0c9a12cc03d85430b6e177c2028d7f1af652ec1fa83f706020a642174301894231a44ae867303763ea213fcea50bbe3c5400c901f2b723da417d8d4d1fb9098e2db85df0032) (q (ReplayFast.packedGroup 6 0x9fe6f58fff1c2a039c319827906be117c90e408f897635ec04785a51c4d04c66f68e6d0dfe39a205dc4bb0032389a047c08f017623b44b18191231a0f0c0988df128ea125c2648879218e238403194f682630f0c7098e6b092e132443d8895087615c205dc08f0916125c8c680bb28ea04c434f8fff1c2a1cec13f41319c4a386c264887b112a0be205dc08f231a04c4a3a83c3017637c2157c3cf1c3502ee24582af1ffe23849ec88d100c616f405d42af892e132443d882d1c4a0abc4e28e1685f31514046427f84fe38ca098c49724b64de427783c31cd6132443d88951bfe386c0d181310aee1d34733408f897635ec6ee808f07da0c0c32a84df28ea0be41e1c69f1c490c0ea3a84df0caa0f0c24b840906064ecc58e8e008787125c61383c30aa612bc8fd81bb084619841824423892e132443c90c71b4a10221e1c40906071a7c1e142f9892e0c0c2648007008621e417c8e3287db023c735865507da39ac71185431bfe068409cc1391c490fb632a8c2707d9102e2888df087db0fb4204cdfd0e0e37ca1f6c4971a3e0f0e71983738c6634ea181c0e716cd00368638291001a48b2135d06f21ee1d2c7db84ef26fd04ce13f8dde811f023c25d80e5105606e45ae86a10d3e39bc047826b1bfe18a43e59103011e12ec072882b026509ae047882b097603940dc8b5d0d4237ba047cddd011e089e9048e248307125c0fb41398d3e125c8e5800716cd023e37e8d1f1bed019e089837300ce23dc089837300ce003c25d8d7b011e04e4113912d0a1630e49208431030606ec135942b1d4e4ea41f68784844f490432a8ea9044e16b481142278caa089a17ac7370e71089e24b8f6d24c64eca09cc503187201742168613225a14749208cfd0272060c113875d2bc20bd415d4139a4124904113813885eb184c14c829d056a317c30891fd2a2504e624b8ea9204600e42d692c524c62d9a081c48906f655b2047c4970976040c313869f248230e40c1808f105604e49d4942b257200e496b413990f621e453f8138811f44b428b851d2482191467e805d22ba140c234808e830717cc34f8a01050e536c469888110ee4ebc81341398376378c7c58823011a10d46e44103896601ec67e9241187244b428e810310560bd40dd83c31ffe182c09c875d01863aa46f187c50f1a43147cf914f1f9d04e60dc882b0142073c561871b2bb6179c2f583030b8604e40c1828b084600d21e1cc39096633f405084890c0643dc131916f04ce2dfa1bdc4890bda11da17ac1b9105644b428e8c39248212cc03d8cfd11fe2804a25829d056a317cab78fff0e3621ccaed85e7060604e41ad91a50a5251a41bd4103a25a145c28e924119fa01748ae8503241211a4081808f844e07741ef83e7011d040e61c805d0a0610b430992091ffe040c03d8cfd092e23fc5008299053a0ad430891fd0b4e170c11e81b508fe0f0c17a903b067f2eb40428bc685eb3aec13f8e9685170dc439b82f482731d641c4408f885210b423589191615019e04781390516122c39d8f0b04ee019c78e42db9e1e023413f8f0a8517463478c4139811e0164245809f001e125c25d8d7b00ca04e434f873b26f213bc4b1819102620a2c25785190cc23f3490c847b0e561cc439b866d0b5216ac0dd929527510a2e032833f1fbd02ee32284970cde12bc28c85090aa649fc0dd86430e6202ec2cf90c70b561b3209cc13911da0fe44b1819126f213bc8c68059091636347b6808d243253ec14885490fa6476444a87f5204615c48a78551081104e6032848b231a1cec7ff821d1fc1023e25d8d7b0516023c01c813905b61aac78742db897635ec145808f027255ac6f18a7f10f621dc3e5910301ca3d44099d20921ee04cc0dc84ef16b213045ad85770b221e3a09cc4bb1af6003c145808f086209ac25d8d7b0516023c9f5882b24123c82047ce730976039416d8e9f0c8a1d3404785eb0eb2367c1e8408f9d3604e404743d1905606e45af42db897603942fe9565241243dc57e83d1105606e4205850106062d5c16d8e9a8bfb3aa4099d209105604ca205c6e91d090f46680956e8517003c1e8840b1ce6019419f828b1d36137e3c888e0881710c413544098b5655521e8c3d10caa3aa21e8c6551e32195401c84970c6653ec14891990fa623e453f8de30b962d1c6c683051fc10a2e34f849729f6431c43c942b099109ae34f8627092e00e413e8aef1322019c3e687c514fe1d243a088c711a61ec443d954328b213249d784df0026102c204826b28ae211c437828b120222e41e885fd0cfd1e462f5825114991e3e39e8b7e88ef47442b7437382260dcc3c7800f08ee23dc755447788ee490481285ad0a860bc480087911fc6169c61384ef26463dba3c8d2d50f9a31dc3c644778f2223dc23b8eea8f2340a49209209204a3dbc8c28c868f1f13b41b9478d8b5a12543e288750d851e2624a85ad0a864f6a3c2c4950b5a20121b9c373022511de25d9317002e238477383011ddd0f6625d900306023ff2178c28505e10dce1ec84bb1af60dcc3c690291d56365400792091ede18a43e59103262e098c00b847729c90dce1ec87890f0a3aac01c83731ede140c2d38fe30506563c8164373807212640d083732059142625785088f1b169400747899e361e1600784bb1af6169625886610c0e58644a581f28827) (ReplayFast.packedGroup 6 0x100c811417f82fe003a0e1cd7b0acd05fe30384b108de198422087172a0e07ca098c015000e04c40bf8f1b06c211440f881c32ab621ec43c86a7232656ec77e41c3891a00fc22884bb00aa3b3451d81912ab621ec43c86a7083a177c2e381c3043507c622881f108a2503c43c8627080a2a3478b421bab763c220f8d5151e9105fe0bf8f1a838710149ad81f110f505fe0bf84511de24eac78e417f82fe2c7c76681c283e322542a494132509070e0e182510bca0bba0e1c49705b505fe24b81c302fe09440f8869f1e3107c601f846d08a24bfc1b484f70b8e293477c41c382fe3c641288055007e125c2368451080a0a5c34f940f25fe0da443e84ef0b8e1f04a6691bb29263a040e185532556487c0e681d30d79070e4708f0682ff114478c94ed1e1504c600a800708a201940e1817f204a04c4a06808d10f621f435387c12326086c7b7417f800e07c425d8415027e05fc7b8803f00ca1264228840509ee4bfc181902682ff2c7c766808d038a05fc7fe421b80aa50520f8c289007e11446c38d8b007a408a0e1c007002a07c410d902900ca12641138451080a003c7b78311205a070c7f14227800e00540f8821b2052114402a8b1f1d9a28ec0c89001011a1524183902c8437001c00a81f10436094415182fb1eea4e148f183b7044d0bee2288f9d1ed90a8e128803f08a21014151841d0b8e0bbe52682cf91c2003a10dc00708a2086c0fc82cf10ae21f47478fe4859f11448c98f5e8437001c00a81f1007e114420282a3083a07e42e38fe1091a2c7c766808d22fe199c33292b10c4a086a151c0650932214c42b90c710fa2bdc9a588af037619cc95583371061086e24c9285001e0bbc28c86d5173216a20f8c21b05f60a2401f846d08a20944151841d232607c42e395831f290a8e42b887d099640b20f8c251007e1144202841b083a0ecc27785c7149a0b3c1a292ab03e20a8a1a2c8e11f910b3e24c82ce85f70a247f1421b8512126401f84510ba2086ca284289893200fc22884050c4e1a7ca0793e525fe0da4441887b1102158441688d32abe550c1ce41f980ca2c6200ac00708a200540fc84ed00d107e6003801503f20a2412c846d097600642288ed9092a150ca06887b2a063b6a144c2fb001d07e600a800703f21ddc00a41f988da00fc22884bb1af607e473c8d0b1a0e3b6401ed40d007a0a220fcc60709621c8420286b1088219840f9894b28561894509935b0e2e21ec237854c812318cc2a4819d06be562450b401581220054003834506ca003c0fc8415097649041c2c13f205907e62288497001e49041c283c30aba07e427c951504ea3f7a0fcc1a5032200fc22894811ffa03e46a785c703f10f0e2288497080a4bec28687c514fe21ec7bb935a870b125c1bdd23301190d96814845108da4054920951520450d160488015000e3aa41a2841509760d9409f8eee86cb11b49208edc868b003c24b841509764904a15813f26b621e4add8ee88123001c22880691d56001c2288069000e12ec072845101222e52188c2510a262382181c543281a1b6c43c42ef80ca1efc3e99333185a4d2a0f8c1bb029a1f4200ac00f000e00540f882ef0c5a01ec228840511c23b9ca4e940c83e30bbc20286270d3e49042718ea6802b001c17786bb002a0c0c73f8d331a2634440f8803f08a20a242634303800e0bbc35d803f002a114425d869f281e514443e85c70f8246ec47080e50a3d005600382ef08a200542368edd29da3ad200ac007002a0bbc01f8451244a3af42e88d4f2a15005600382ef0d7611441818d111a2639fc00a8ebc860700fc228840529da189c34f940f1cea33dc67c945125fe21ec1ce882d29a10bfe38d853e84ff0a14715426ba34602f211ec28514d1089e517831105fd05be1418285207104e63858446820714445934007800e38640078103000e3fa2081c007020609642598cfd014212ec6bd8c39225a490498182270272122c02c88d126f24864308852104ce3fd40db816e827312ec09c4227a25a145c61c8603096633f4050918d21ee04cc0768501237e2fac3ae416f995e17120a1c19d011904e6076931a8267122431e91710a1d04c61c293428207001c08184bb01d64432089c6d31fe9040e0898f0d00ca12c425d80191af63fc46af8bf50c0e5864285810328363fba081c4990b5a150c08194e927b9044e74e81131e1a0d947f841139e1a3a740899317002e2384244873b20d646648194113a41205bc87b4103a18e21d405e858b050e1a6a047c4990e45001e003800e80cf1d242ce400780ce044c04788f70226019c0038259011d001e08980670206023c7139241000e19546ee80e71c2639ac09c4007a482001c7138e131cd601ec0508497060609fc61c912d15fa170c0a18035006e09ac6ed81331bc1001e098847f2412089c34f8e1b1bba001c7114227892e384c13f4103897635ec0898067011e089c920808f097635ec7138e6b047a125c0818e250d3e37749d98dfe820712cc67e912d0a2e040a182c1a11bfd08f603d8cfd060a08f417cc5c31871089e1138e26826339249048130844f089c181924105f10c0e34f8e1b1bba22ac6ff42f99c4a39ac11381b9105612cc67e8431091244b428b837b084e148c2928521180e2ec45fd83451809089e92082270d3e386c6ee8e23034a001e96b80071349))))) (q (q (q (ReplayFast.packedGroup 6 0x16b4064c1a11ed502ee06d88d12a524de2048c0150062191400380bb012216b4a158fdf1e2e0e2c85740bb884a259a048c69f000e01d451385c71412257c23284ef18a6110a01ec075223d00c63228007018a00541e380311fe6001c06284bb260613247fa85071fdd00569248007800e00f40488015030639ac09b80bb019202e425d800f1c461ac42db8e2903b61444aec41838eee0242064c015007a12ec6bd818301220a546f84091802a024471340b5826a488a048c09101761a7c3138015080a138c24b800f1c460a449ec88e10be6018ca6d92350179024604880151be102462368091030600f400a80d1017606740d588a9015e02d400b846501920a1c73593a9110221e446994db0be630e4add8e56833b060c3c0803c8177005405d8e248307060c00740bb801e067400a80ba833b070400a819c8383060c0488b1f092e1234470801702fa28ec0c880151bfe02342a494751b95060e00a8ddd097635ec0038015007a060c0ce8405008a070466e8df11c4639ac2a182970ef62144073840b00c61c420e0c007002a060c0ce84051c4a388c7358543239630e43038e26833b12ec20a819c8307024401e8015000e12ec6bd8183283649044708063038207c42fc85090376377418287111be107066ee8405008a172c3e28e27011a4bdc71241838976006492088e100c6060c0e08ded1bae1aec2848def03764a5443b41c1a48207020f8c8e100fe005c01184af0cc256940d4836706aa17320e0c4bb003237c4a39831128ea2c7470b41839bba01142e58a7f10f612ec00c81831c4d06f631391c11391067609f8e28811f389c711808f1bfd024601e8091033a12ec6bd8412833b0674048803d002a001c0de8df11c4e386c0078499052207c4712827b0e9a557c0e088bf105a388c8638553095e02fc0dd868283e306f46f88e1b1c4e3b341578dff03e239ac711808f8a86023a0f8c00f1c4e23840318311043a385a0dec0d1080a389c007807b0c66418c711931f11421e220cec03d002a001c0ce81bd097600646ee8df1256a3894022958f1c5106f670d82a11bba086c0d281f8833b005470d8015000e377471381a525f629fc43d818390ee38a2048c19d002a07c401e8007080a12ec0c18091003237c470d808d1c4a12649ce4091800e005401e819d030610146f88e271c36023424c8549052218cc8598090830703443ca868106d6389471381830119067600a81f1007a001c25d81b5033a0a2415182a10976006470981f1037a08ac113419d802a00f4003821b09760a8c00c8ddd1c4a386c04692b5033a01a2151cddd1c4e386c199808c852f38948e58e26851303940ed8b550816388a115c46d1cd6096472382f11bc9089e12c8254837b089c6f4942b1c2612540de422788da024c97d8e670f1a39620fccddd001e388c3c692fa83e3050c70d41c58c5a2d2c69841c1aabe56ec45f419d833a07dc25f84bd08b506f66f58405284504ee0e084dc8263123404f84b70792074445488892452032a047c6fb077100f600a8e188067064469e40158066005400384bb011e572425d8451082a04ec981813126b621ec3539193007a05fc7b0403d897615f401e8f0c82ff01547c6413b897615f40078f0d1fe20a24a0d8ff2811f12ec0198015000e023c981845109760064018935b10f61a9c8c9887902763e14add8ff282772c7c7f38ecd09760064018935b10f621e40a1817f02763ee20bfc8950a9256d42b9408f897600640198015000e3fcc10d80eb22263c340fc8fd4807b023c01f84511f7235246a5803c811f019420a813108a207146d88db3011e41a209dd5bb1f75023e7fa86a3037a132a019c0151d3a0054047800709764c0c01f8451082a00cc00c857d02621be47f88d591aba1c0c7f7403389764c0c018935b1fe600cc7f7408f802a001c0478e9c81e703cc97d408f8eee356422891a10276086c047935b1aba3c3443c887d00ca0ab49b6413b88a2468401f8405001e3fcc6ae849724823c342b592fb0abe15a492792ff0d96214a098c4bb0932125409d4031892e12548354015806200540988007097635ec007821b03e2034424680b511fe1d8c14c807b0966459467e82270356072c0bf90e6844f01ec25981dda2ca077447f41f1843611440f8821b096603441139271034e0b92113c0d1013e015416d82a283bb077418d842e82ff12eca0e83470bbe16dc11583d880630054098836b002a04c40688007044e00c441e817f10da49c423281ab05dd05fe01f845102fe06ac05780b5002e11940648287052e40943758d4e852f11b401f8451092e53b434f95a325fe17cc27b8c391ef100c600380150262089c0688451097600c44368465052e40942d6955285df003c172c07b0eba110a14bc03f08a2125c34f940f06d221f42e387c12376032414395a30be630e40074031800e114414b803120010b6e03d805505f21612151c07b096623fc2088147067a0c4a14bd4ed0d3e503c1728fd6844f04c410dd241001d05fe228817f001e1d8c47f828703760d5c9418f7e82ff101414b808c826312ec09880071af605fc10d84bb08da19bc3c18019044e506c7a4422789760064236866f0f06181c2588d2508a21014a06887b263e07cc312894a843705fc098800708a210143bb94211e2d05fe25d8131000e35ec0bf41f19eda) (q (ReplayFast.packedGroup 6 0x190e35c957e82f306ec0bc44458956120c2678607088918c67e2909b0e1a066c30bc74322d117f69d3847b277917e635c91308be355f404645eda48e173607184ab0c0e21447ab807f0c2d05ce212800e81df07945a587a30c56152407781728b8b2d2c855400388aa000a2d8d52d1eda05ec81145ad989e310c62687931fe9169e07084d686df0dbc0df459d8946431c43a80bf0b1e0a1c3af85248b2318e400c84ab266a1214ab684990a9a1bbc92f457f8ed611ac25584cd075a578a0ffc4ab0afd05860b081fe8a8f19042a34161849e038425590d31b02433c039807102c211ac13241ff81c209749a381ff0f4905c60b882ba8afb019424a426b80023fc2002c2d319c100062528291272609f4002800104d509fe13a827e8adf07dc0464241848202022b5c55312e2204a236c1ab087502ee05d846c8ad3174492b82812221157e15886768abb506c3bd450983521bd2006c4a500190666021918882f306640bc44bba83614220fdc57903f5126623d86ac812b126404a40bb81c202ea00fc4bb003d0c8618c83208a9b12ec96f45358aaa4e02292ccad0031148e8e180188a3f18c400c42e189760b82289c6dd0031143e86880188a0f0284051861a89db0ac429a420794c6081a1b1c4890add0ce625b8338863f0c7c1b144e384ce1d4a260c405094a189c26044df904254fa26ec7fb15c1132e23484ce8993136c2fb44c7852223ea262c6632ada456a24ac4a5092913069f39256897f14441b9427f84fe38ca25ec285015912ee2428018893312ac00c4445894e1114a0380171521125e2e38dc6892b0a44876953e88ff0b4c6814293848a0a4c80144778bc63a42048c5c7012111be25382d488db037c26b804d04ba22ea22fc25d01c250b404d84d700e614cc1d44007800e515222dc0070be1115600388b488a3001c5584447800e38c221ec00719cd10ee0038ffa886b001c771442d800e407a211c0071ba5104e0038d788817001c6be4409800e3a92201c0071dc90fee0038dd087db001c6e743d9800e35fa1e7c0071cc10f1e003909c8787001c85043b7800e40721d9c0071f310e7600384548717001c82b4385800e419a1b9c00720350dae0038e5e86d3001c7264365800e401a1b0c0071e690d260038e02868b001c7b4433d800e3e0a19bc00720410cce0038fca8627001c7084307800e423a181c0071f250c060038e5485f7001c82442f9800e4172177c0071b890b96003909485b7001c71042cf800e38ea157c00720810ab6003904c8547001c8184297800e4142146c0071c5d0a260038fdc8473001c75b421d800e36a210dc0071d81062e0038efa82ef001c78a40e9800e3d1a05dc4871ead00567b28f111fb202447fb400f9fda001e00384bb002a03140bb800f24923fbc1808ff4802b062c00a800704ba087405d80e9001e086c9a78f0b1de209d42d69320802b05dc25d821d0af20c0407480151e6d0876003800f00ea03a41678f1683173c34074c0e9031612ec0bb80191fe6086e0038177049e17948bf93f703da05dc2f28a4d000e090c02884bb00325132074c007031602e425d80e9014a003c10d800f000e062c0288177049e17948bf87eb182503a6003818b017212ec0bb821d001e01d411c80e923c617944f48257041a4b8c9c24239800e003ca5f818a843b001c24c81772476003c9248ea705220872115c71b0751062e05d818b0472001c0078075097605dc00c8015045623841c24239897605dc00c947c845712641b9418b8176062c1158007001e01d425d81770032353458e88e128cd08ae0078177002a001c25d9249027e3f920c5c0bb093212ec0bb8019002a40341b98fd88177001c0bb818b247612ec00a80bb044f04fc7fa418b897600540bb80bb0315087610e8eac831704fc7564177800e12ec0c58e0b02ee3c64007849900ea4924428902320520a44815821d800e1a842d8418b802a402c0bbc00702ee08740078075008a12ec705818b2492214478d83610d3e2bbc53f887b0472132210ec015000e08740628fe8843b00540c58f10843703a4a5f418b801e05dc0c58007248e01d4022919d04fa086a0c5c007001e05dc923818a84375394262902c8317005468f900c82ef05dca74818b000e003c92380151fd23fcc20286b483f356d47f3418b81763fbc0bbc18b02ee001a0e0c0310585062e05d80070976070470587211d4e003c73992471d561a7ca158ead09920a440c541bd8a9606f209dc54b0275070600a8ea0833b0a0427b81a30e89060e06d868b24f905de06d804d0eea003a09bc5d10e2902ee0039249001d005600383fb002902460f494250691005600a800e80630fdc99e4015800e465400a80311fe10056003803102ee001c8ca8014807b0dcc7ef40158122001c062801506c200c400380c51e32531401e4091800e02ec01891951d5100f61b98fe0806300c400a8361097600f4a749303099221ec44a882d026e03a47fa937909de0244782906a826f1a3c003409191a2171cac58ff4807b001c0188015012253146c78361000e01d409b8f1b204a364c7f185ad0a864b5417887c5141a09744cc803d0b8e019e96a87cd0f62231c3e282830c5a0794554862b1696196c1468066826f001c05d8eaa8123001ca6280150122001c03a825d133200f42e38645000e54c4513843d1d5e) (ReplayFast.packedGroup 6 0x3a6a272c4052145104e0d4847d08f647ec91f81e1287e0cbc0a3859b0cae284a09dc0050276006425584132b4e326470c44138276377400c84ab25323a721e7c55701f211f48eb8beb0eae16f4331413b800a04ec1e795a709fe38621e7ce9d029f04ec6ee82d302c2001209dc409001e0b6c164800480df16dc2ef8b62800b01bc1c5800480df04ec7b2814f079e029409d80050c7200642559335090a57ec8048d6b0946430c314830f011a1f2c2839103037e15542ab900f00de27821e7c13b1d4204ec00284671fd1053e09d8e1d0276001400c84ab25323fa209dc005071604ec1e780a50106001400c80b909d60b4c0028639003212ac99a848509ca04ec1e7814f0172104a1e7c14f1ec2053c00284671d05053e09d83cf000a029404180190172053c275c0e321a1053e31c801909564cd424282d3029e13969cf8f56829f11840a7901288c302e433c43ef8296404a1e7c4610276001404680f109c20f3c31c8019090a12ac04f81bf0a2616ac98483ef202513860468ea71eaa2432230c13b000a0f3c23084670c72006424284ab014606fc1f78fea88cf42c400c4461800a04ec1e786390032121425580a3037e0fbc75143cf8c7200642558580827704ec6ff8005003212ac94c8f608717559c00c414f8a8613dc0a793228703395c4b58e0e829f16ac289413b8276001400c84850c72144c2d584f723ba18a40d085c709c21f2a09dc0050a1e006409d8e9d01ba386209dc0e101be3772002c13b2016001409d8f64800b001409d814f07020d9401d941b2bee029c3e282c720090e061c08005029e04ec04180b906d20e2a1c0c14f070213ac09d8364870304ec750414f82763d9409d8fe9000a04ec0a7803b2bee029c3e290c700ca40246b78d6b0946052c2a1855d200a101c393414f82760d9475090b11fd104ee1c0814f027600141e78ea9010602e41b4941b00d2102e2269014879f0e04167814e870304ec7b680050276053c20583cf0816020c05c846101c618a48d090cf09ae1f14226846b0b56431cadc84590a86299c1c0909688c302e4034844d05a618a43e290c7204610f6032814b0d624052205d0b11fe10f3e09d8ea8829f0edc09dc3cf029e04ec00280b90816020ca0d8369082701a4206c44d1ecd102e09d83cf029e00142da84b5007e506c53e848719da3a2c22682c70a8e0994429814d21fe106c1ab8e84879f053c1a2435789de176c352414f829e00141ab813b28361014032808301720da403482d3089a13dc31491dd03424b4c3e287cb0b8e440c80c811914fa15fc2da8219283612d43a18fdb0aea094422c84610762146c99243b18c46173c30e436b839a1b821b4c11914fa121c0714357827600140a782cf28363a8c22682c72a11053e09d8005283619342bc803f093e11348c9840b0826214c42e90c70f8618b433e9255167e47ac0a7933284cb12d422687af0bfa1ef209dc13b1ed6001409d826500ca00fc10b8f61017201a4169808d089a1ac47b3426584ca04ec7b090b11d050cee2f983228277001419d813b04ca019405c84f7234211341ab83690106029407143698c521f2c88187c5218e068486784d708d616ac991857708b21d0c05e82871352426a1abd1a1089a13dc96982d31fbe159c809433b84ca04ec7f790b11d4d04ee89e800504ca04ec74e848709ee128c25584cf0b560cea1a4ca130bd2186219dc543080a3fd43a186c6827742c42518405017204ec0ed851103623d540468bc322e6191c3b2413b85a6150c20286b11d46113409d4265868a0dcc00282d30106099425f8357089a193400784b10c0e4cc4220866103e60c5c4a585b702d2190431f8a130e2e081c30c426585a60994226864d0d62003a132c4a3080a150c09dc40d232502ce2358465093e1014863885f16960c8c38985f30b0e4cfc34a4005816638740598e250166001470f813b067609940598305058e546a19dc2650166001470f8dff093e01142028e230a86068439342cf890e29f2132c26501663862132c13b016642c46ee413b85b602ce09d80b31fd104ee059813b06c902ce13280b302763d82059c2650166001409d8feb02763fc41678629058e1f12167c13b080a3fbc0d084f723ba18a42a1864a858f16d42558a7d08d211ac0e14265868a02cc002800f076e35ec0528045080a19341ec849f034213dc372828908aa18b49f48e410f8a171c5a59405038215241b9829f011a074c6bd84b504ba154c01781b90e5a06244b682c702d900be158825d02e2008c017816d129e48bc1b383f50c6d02ce05984ff02763a720e1c06d093e431c42f9255167e06ec14384e48383095c028861d0c46182438d83b0827703842558c1909ae11ac17e825d013a059c0af853329620992059c00f0166102406d804d1af609749a3833a816735ec20480db08ce1194235824f21a602cc99a81c0822f14d43674005a48e3874923813b0386491c6ff92470276001408b8e1682770b3c002813b248e02e4189d0b10b46121c04f84b10c0e2fd4a0d94170a4e3994ad082a7021e1a4a167d2471bb904ee002924706920b3c1468ce5087a0da41e7941b0aba0dac18984a30275001600292471c31070e70281c32836399a0e1c5432b7216bc73740058386514c00285668113006425580888cdb1d0c6514665893e101c41886252391))) (q (ReplayFast.packedGroup 6 0x8c43464031804e12ac00280310b2e40146b581610166402c05280b90eb209fc0ed89cd036a186c5e18bc50ca20cd213fc0b304fe498470e89c10f96440c804900f09023fda13fc0b31ad600142ed8251027609f499783070f8a270470e4161804e12ac00280b905fa009c01880b3000a165c80280b90c3649543e98a7f1c3a00e42e54031804e02cc00282d302c200c405c806904fe40542268e2484ff1d6405c806902de094413f932f063d09fe4e692fb0f8a431c15689cd25f61f140228405054d05be13f844d02de404c80c948f1ff109fe13f8e231c52523c70d431f85a612ac2ed9527063e113413e8405269a1f14ac89012863f09f49a687c51c3e0c1e42f90c701f2127c0369255167e06ec1439557120a1a5c3498a130be613f48538534806302cc002802705a6058405c8069095600c417e82e3a58a4bec3e290c705c6486c73342e38206113484b403180620b4c25580b905c60bf62099335008d0b8e02282e30506172c3e290c71c2e040c226904a85c70114202934d0f8a431c15382ad80ca11341f742a781ce384c1c0825f893e1c9a129c0e71c2615cc0f5c7431c51011e07c841305ba06a402387710d22316c30091fd0b360e5436784f50bfe13f429a404786ce0eb40c3403185a6011425580a50172094410d9351265e171c01884ef083e21743e785ca80630bcc02d820b03d617244ef868d02ba47f414d83f50575009e0078365016602e40348005014a094c12f82ad144635ec027816304ba05b49a38031091e011c01381b4808f475c091920d2a9d00c612e8eaf00e24d1c0b18031054e011c14d42a79d5e01c4039934702c605b402784ed0252141418f93732a9d097e05980b900d20ab404c80b3008a094c6bd8005009e058c12e8e0d1d5e4d1c012806300e20b8c21d825f034a4bec3e290c7017a0a1c2ef87590b6e0a9c273920d20760e1c1b682ba85c7018c0228d7b00620b8c3e98a7f08aa02a2171c38f0179094e1b282531af602cc00280b900d20ab4128932f144612d42ed81632a6e05b403895250d9e284c3b38697053e071a129c0b3000a0d9405c806904a60ab61d582da84a702e4128932f04a610ec02280990bb6016c6bd81632a6e38340b6802500c6549412f81a525f647d43e281bb218e555c05e896d050e1a4c2db84e70c22083a12fc0a5097e11448fa40998172127c04c425384a235ec05282f326a24eec2e3802503d654dc07282bd053e47f4a7a936704630644277916a829f298c198871b29ae14f2059c14f01663fa20a7c0b3000a053cad38ea08437527c5f785090a5e132a0a7c365016702cc1c580b3029e086c05c800f2aea0da208dd33504a60cc457582e3023643f4118421b829e02cc12f821b000a02e41b48163009e046453e857f0b6a086417e82c704ae0ab40b6932d036a520a163c163009e046453e857f08d616d410c84b5054e0c6c195851b265a197429e42ad800a02e41b4804f04ae54dc1798a48838f058c02d82531d5e071c996425f817200140598553029e12d410d85b506d229f408c821906d615fc12f82d3054f058c0278ab9265a1c6c38c954e84bf29f408c857f08d6001405c8369096a154c2da836b16fa54dc012807304ae013c25a82a70ad646b4671855e829f02cc002814f2b4e097c1db82ad000a569ca0d808d0c9a1524226941b2b4e19341ec82d3144612d42a38665058e214c87f8288858f176c12886cf2aa2549a156c00528364aac0dd80f9034e569c02a864d04cb019422690f924a9097e0a780052b4e0b2416d414f816610242da814f007e0b4c25a941b1d523a8c22682c70a8e099412f8853029a174420d83571d35097e01f844d058e511a09dc50517de1d64a93412d8dde0e4a013c25f0a0a1c5c01381288167001409d80b3025a119c31c8019090a12ac04f81bf0a8202e47668b1f01064e841898513093216ac2f98fef00ca128c288814b0b3a1f54449886306463fe480c814310c904b6059813b003212ac31c933500ca020c05c850f0a26038c2d582d3273e05fc0468ea71d46152c2518511029611343eb812d114633620bfc019090a12ac31c9335014606fc2aa8557099102ce09d84eb0106001405982ad02fe0c1c2558487282e16ac7f7808d00ca128c288854b02961f4c3ea87d7112a218c451858f0b1a1d7c2858bf5078e3ffc81595e526210f1e2518065080a45d431286910be60c8c2a28ff8855b020c00282ad078e0c1a156c0b9034e11f407c805500ca1014ad386b106e60edc32684a30a862d2c1f640b3800a02cc0bf8fef011a0194251814b0a961f4ca818ff082ff023403284052b4e0dcc20083b6816700140d68055010602e40bf95fd01722b8c07c81ad00aa0194ad386b1055a0edc32680b701660fb6226916c878f01540d395ec872f11a48f74307800a02e4075850702fe12fa156c1ad00aa020cad3883d05a60f1c1f680b708ca11ac9cf830728da4ef442990ff072e0ab2283c0eb02fe076c03744eb827600142758e9d1d523a9c2838ea91d4e3a7c67880f90d623a8c22684090a8612ac03286650f7a214c44990ff1d36016c75686ed13dd0cee226849f007e2bdc3688c410faa171c119886306761872275c13b000a3aa42758ea70a0f02340328405080113ae753854309463a740d48cf519e210145a588530aba3a8c22690ff072e) (q (ReplayFast.packedGroup 6 0x149bc84fb0a02234404f84830956297c6af803081333a7404ac00500064b3498e90b11bba3a0c04a808d01e2138204ad0b119ea001488a84830956028c04a8ea90c7246fc1b185550aae13147484095a1623a9c0028ead2b96224c3169405088a3a8a044d0b11ea9020604f863906de1532038c63906c5011e051804680df0d745f3818c80b7038c541404789f61404018ca1317ce06fa001c047097e00c41b9808d094600640014047806200641db8373000a016c281805d01f201bc16d804703220694095843b05e60a2496a87c5218e2c9c3a8915c808f00c4002805b00320edc03782db0072011c1b9406f81f2058c4c681910a06257c2e3837d0876177caea405b80620d140d08373006200641db805b0689011e02380a680b718a4023c7cb2206572c19b4031800a00c492d8408806300140188409008e0d141b9805b0e8e023202dc09f091601642ac93790a0212c43308d7b14362f9c468404781320d143268373008e00144768543068a10ec0d18019076e1d34203800526f213bc926857480630b6c0188408808f4bac046403182e60012013c7db09c900160188fe9004e00c41b280051ad6013a018c047004e00c4059805b017202942e6405b808e009c00282d3009f12c433088510c0e2fd40f98023002e110414f894b1356284ca0b81ff0e2e14a430c86f70251011e013941b008e00c405c80b3014a03940ed84bf00dd011e013800f09621984169855c8063491c013c02705a635aa013c0270032121486794170b56559c31c80b3014a001405c803101c6013c0b1804700b601c420780a5036a273402792fb0f96440c38685710ae613bc39e8125024e198c097816c80e318e400c84ab266a121405180f9037e155c2aa849909b60f3c3318d2312ed016e00c8485000a433c05c80b3014a038c7f4806d093e058c0278019090a18e42559335014a01c44e681b525f61f14863885f167e0a1c29286950be6180421f850b00b638340b681bf23ae0494399927a80e30064242863909564cd4ab380b9014604ec0df87c509324bec0c883ce808f00c47f48027003212ac24295670c7202e400280b3014a00c499a804700e206fc2a0804501021f2c2e54081a206054400c8485282e16ac693854c80e3006424290cf01c612ac31c8ec5049615ec309851e80b71854309853b0cc613f41cc4031804e006424294170b5612acab386390166001405c859722c205fc01889cd00b6186c8028e1d093e0c3a02dc9cd008a4bec3e2805b0e1a05847fe86592135016e863806d277a052c71140318032121431c84ab266a559c229851f0a9a132404484fd0c26184404a80730a7626142744027922a009c018811914fa15fc2da8219000a288c05c805b00e20da40278163058e176c12b81c10bd24cb436787b90ece579a038c0b9000a009c018805b023229f42bf846b08d216d44dd8219144612ac05980a500e601c407b851b0dc2167c29e8537037605143b3871709de1b3c3a985db0c021a541bb82b3056a18742e385bf024204741bf83bb139a3ac419a916b20e101ce0ae816523fa0a6c83f4071823229f42bf846b0b6a086425581d9214a579c1d8876700e24a1c103405b823229f42bf846b08d216d44dd8219095603e41b5805b06d2013c0b182c716fa2ae408d82ed07fa531a02dc4ab0b6a29f4234836b01f204642bf846b13760864a8b90a5076204b403886210c1218048fe8081040e306c3b385b300b60814af38181024501c638d8611185d00c60188d5b020600c401384ab0166029405c807103b627340da807301c6135c8678b5516b216ac235861b01e60b8a039c0b3014a040c03881b5139a02e40ed80310eb201cc811851103f22f12039c103016601c44e6803104fa02ac3e290c7000a02e4039861b24aa4152039c75904fa058c02780a5036a09fc12b95372a4e05b40129483024a13bc36c85c7086501c60598027006200140818fe90956029405c80711e423ffc97d87c50f96440c03980e3219e405423593bd1cde1204733407380e6058c86380a30956405459f813b050e18fc0a482b1060d01ce0b180f90956176c12b9525265e0c1c80a4071814a02e413e807100e6038c0b78b6e80e7058c038804504fa02a43e28073029d05867fc8fdb0dc64062039c04504fa02a43e280a3095602e431f866b00e6052631f8163009e1ae42828717296214ec0f78148829f3fac09dc4ab266a217c863849f00da2cfc14386950be6180421f83070a1614142fd4071808a09f405487c50956029405c85db00e2038c867813b08d64cd4039c3071fd501c62ed80f90956058c12b95372a4a4cbc039807102c2505c0a7846b075a0f4a0b0c5db04ae4cbc07c81632a4a2faca9b8071004a56f4041805b008a09f405487cd118e1f1405184ab0cde13343ac830707fa06fc3128a1309fa14d40e3820f0b5a149c1e285c7073a188436c865b10d221ac34487b511ea0f3438f86d718b9040e0188d5b000a02cc01380311fd212ac05280b902c2038c26b90cf0b560bf423581db01e60b8c811851116c103ce02280f30f8a1f2c8639103054e18c40818252854f4ef412941618956058c05c82fd02c209fc96292fb0f8a431c811851112d649547e3427f9fd601b4046827f05063f5213fd34d0f8a431c8cd8fee82c3013c05282f304ae1c3c0b685c70246) (ReplayFast.packedGroup 6 0x129c3308d911fc640b4371900103520b745c282750f8a1b9c7df81bb0c4a38dc2aa84c8823b020407b811b0006049405c811c8257000c812412181ee000c01c8065042e409208dc00300623dbc966842c81ef000c713409d81c64a72018c00300610226070809d0b4d00c608d8031011203dc241873b0002435c7f0411b81ee00c4241873b011240a47f1902d25aa1f2c88196290342572c8124031823640340449029034244f431484f7204a1f2c018910308b215d43a1902c813b0c24294809c8237022408d80012016408c2a195b90b5e40aa08dc4a50063068401888e100c603dc0208a7d08d23d6c8fa408981ee00c4044811b094e197cab380cf201218a4006c00d0f89046e253900d0cbe033e98b90f7002e5022044c03101ee197c2d581a10c521f2c88180ce8063046c01880818006405a018c00302360484092849f080e03dc6c88d952c524094018847704c60222018c081023603dcb14902521860234a058fe300ca0104814928b05061f343e287b1218e00c457b4125800a4032090c11b010202e420a8005023b19e47f9411b89ba0202044c54309de2dfc39e80888103020470f80031c4e4b1c314410584ba027415e82c302be059c29983d706862eea034d58100d1020607b8081020a040c07b92e5020f00147f941058102041407b92e51fd209ac07b95671fde56ec261410581ee040e07081048103041c04086290f8a431c92180031fe5020607b800308be000c2e3808123ba4032040c0f7020e101c08d848502061a6404090088237171c00091dd2015041e2e3810723ba4012083c0f70906041c80981031fd5041e31487c50006003480b410584ba02748ea85a6820703849c140f7800610b40078105020e193407b8365080a040c16d924906e618cc8bc808d1a9a467414484f9076d041e083810985960a22083c10305b610c4083805104ba000c107824303da19c2083c5e500020eda082c43b01ee08441b240f781ee2bf407990d70511040e3fd800315c210b207bc3b7000203ce001842c81df11cc235921908521cc444840c989f6064a059c44d232502ae202875a814757347fe4099890a4b642f2917c812b1d0c628408983422272043c5c72b15020691684c280e3171c082820a80df10b4005864c80cf09e4139823880bb09dc0e2405b8ece297c585805b0b9e576a02dca5f214a2c2c30e4031837607945a587a3092618aa00fc5170a69000e001801f001d00be2a994d48007000cb148004803f007c0468005000658a42a4805b033600641db8a5f005e0b6c01c80310b4a1932018c40704bd00be00f808d000a000cb14854900b6066c00c92490c9a101c24f83b708aa171200fc005000658a452f83d9003e1574326401f80b600140019629003e0b6c01c8065014a02e4072855300320edc24f802f08760694142874d097a0e6c47d80670f9a1f240dd82870372524442287c100ba140c07c835d07420e7c16b83eb025205340438233058100be24f840700b600140019629003e0b6c01c8065014a02e4072855300320edc1ec803108aa0d143168aef11f206843e687c5050e0e6c3d881bb01de46ac144401f800a000cb148a5f00b6154c00c83b707b212d4924801f0c9a11ac017843b034a0a1405587c5218e2cfc14386970d2a070c3b385950c0211e2017c005000658a452f92490c9a01b424f805b00320edc1be8455068a18b402081a123ea00bc47c4067ac52039400c8418805f0a1c0dd802e80b700140019629081258a452f83d90c9100c607c850300ba154c0518a5f2b4a06a48fd83df0696263409581cd053647f41d2821f0571007e02981c88007001400192cd003e016cafa805b003e001400192cd0192001400192cd003e016c98e84ab011200c45a381a1060a27047b687c50c5a50142228f668063297c018851e80b7019c7f7801f0172001400180a500ce016c0028003003e019c96683f309de17747b04067803e001400192cd090612ac98e84cf0b56019c046854900de3dac8138e23008245a439e87430a9a16c2037c08d094614444b5830f0f8a18a46ff40678006001424184ab099e16ac52f931d003e4b340338f6b204e388c02086290f9a1f143e587b1220601bc0bf902280df0194002874322d215dc22c845d0a8213bc1878a910376017c13e80ef1fbd019e00f8003000a120c25584cf0b56297c98e92cd0a86019c03780650072029c3e687c50f96202c86391030ae213bc5488e9100be171c0188fe11eda54c40f28203087a041c203918e80df12ac6ff807102124c8a033c543094605ac00284830956133c2d5931d05e201bc01c80a722d21f2c3a191031b2e366c2b884ef15223a4402f85c700ce3f92037cdff1c52010430b40318c724cd41b1401f8062007c0c889630009011e20b8f6c803f3a74018800500064b3425590b1222a022475380a31056128c0238ea90c7246fc00f85550b21011e2558ea70a86120c26785ab1d5a33d43a1862d00de13bc2908047254a10ac203801708863a8a037ccf503222a44748801b00be171c74d806f0cf500c604a80991fde001400192cd006213fc04680811c5205ec7b84081800a000c9668031011a13fc28880b311264de427d84ef090612ac7828081231a05ec7b6408181023892059d0c7218a453c9a18dfe806300c400140719c4a337466d80708063)))) (q (q (ReplayFast.packedGroup 6 0x377202bc63305220034242800101ea513c6ee800d094e12940008065017a1f6c27280cf1d410036000800d0811015626f875a801b003c0798063011200341b2848b084a0b6c032873b00ad003607980630112189c0068055011a03c40cb8549001e1294202804909ee1d6c41884c10fce214c1448115077a413a006c00d0689018e006834501e60a4402a84bf000e1294046914f0ff21ff43eb80630182019416d4063801e03cc91d8425076e02ac1b2405580c60d94006834500aa10ec07989c511a20244144406380aa10ec006834501e6018c1b986fb046e0cda031c06301e5015600780f3059a23b41b282db00ca0154031837280ab03cc3198291094a01b2006c055001a10ec0d6800f016e11a441e80db07f2020407984a501720edc16d862700ca02bc14880bd0fa604140318508815f003c006843b107a036c16d806501e602041db8057892a0a22006c08101e612940578143076e189c02b8289001a548c1b2400d8e9a15a42b1800c80af03cc04080af076e189c0a180f90322015400784a523c249f44b1846905b60d949548065080a06ec57b87d30faa1f6c35388350f8213942b189ef06e605042e38056815f020400780f3094a0edc3a680af0add003620290dd001902be0d380f9076e0de413d82c905b6019424a828923c20e5c5ef408180aa003c3228b1f247628ec21d8ecd03220b6c03280f3094a0234044835f097e08fa036c0270179018e252806d052202bc3e98081249202f49218063009a0be406d90e4810302bc2a987d3052212945338080815f0a44044862700da20b487786a71b5a041c0578289068a0d948c9904f0b8e015c16d80e5001d015e02b83d91af6113432688e10976009403e81d3042a083a057cdad0aa602e402a92ab243e03e40d381bb03a60734168835d04e209b40f1827b0b0a02bc21d81f106aa04245be93bb048203aa084c21d055e0bec57582650519041e31388d10b8e042432d874d020d042613d810788da258a044c089076d03961668182817f113420e4089801e03cc036923b01120b6a040c633052212943e988cd017a490c05f8063060206ec257851908921a1c04040898c660a44252806d0112019405e87d301ca3b34082c365011a101494240e58522129403280bd0fa61a9c8778633011201b41a28365080a464c942844d011a19344708311002e0a240be81e9087502268c6806d80021022006c2812a9100162578661022100060008005001a559c002806d05b50206257838280db0204007800100da12940468291233223ec144827909f210ea040c03901ca01b2000c08100023fc203fc07f08d229f2018c5ff0e36576a000c06d006200040028e24806302041db8005001a16d4018808100da129405c80890cf20414962830f037640546c48a7c820b02e41698679000a003403682111ffe07c480a408980624b34040900a806302040188f6c81030004036c00300d901fe2da84a90a32260c600851923b60202036c0051c4e01b407980311ede4b34092406d80da001400680f300623dbc6c888e100fe12a433085190b6a03d423489830b3e0f9c040c11123fa54ba036cff308c20202002c089000610b4044810900da0014127808900624d3c1a2406d80da0224326406d80da0414252808900620d1404681630522527c21d81a504f2464405e4105800a093c0448105269e1524326926711ad041604480310689022600280e10006022403ac1050b4d001608e812b00ea105400280311f0e35347b9407580ea04740958415000a0e146a682a280eb04ac08e8075020e105400281230f8a431c9218ff282474d3413a8fd4820f1054002872481ef048c118812880eb041c24281630256029403a8139269e4f3407b83090b86145c1e5865f0c06239c30a852110aa05140da9221024d05160a291d11b4d051617b8634825700c4095833d020e047420a80050bca095c0288a4d1d0217dc8bf863b289904ae095811d082a00147f98fe704220472095cdd5020f041c13e8ff0820f041c7a1811c820f047420a8106823b003c018803c81ef4d3c30993cc807b3d849668fe8801b03dc000800d007a04ac07b811d204504be0d491fb247e13d40f0832b0be90036006812f259a00f4805412f807a00c40a28f6c807b003401e8afd259a00c47af80f7233204aa01ec03d025e04ac08e80f6803f13f400f403d825e052407b814b00623dac00680f7094a02e40a7803c829708447fe4149825600e407b91970b9504be097808d025603dc25284c7001a00c405c81490296053c27c8f80829f1424238821a829704ac07b91991fb1052613c8ff6801b0524006812b0072019410b808c82930034199812f825600e407b80e5a32e11d2006c373025600e407b80e50876069400680a681cb03dc3378031014a02e419b87610b5e03941a285b705ba1db45cf412b85b6388c05c812f1c3e38a42d78543094e0524095804501ee1ea432c808d1c36086c1658e16829300c46ff4145800203da097c12f01ee1f4c711854324cd04ee71484811c3504ae0958e1c825f490c07b412b806204869668dfe823b1294319811b804e2b8207bc00300623dbc001842d01ee000c08d812b023a049420284a30072150c49e9028823b046c0928121011a047425380f7025600e400180b9025e150c81685af0cb2086c800412f880a) (q (ReplayFast.packedGroup 6 0x171c00384b7037e4afc038400790e20d9401f8007011a0d143268373032e1d9427b806b089a067c2c1916680e3175c2f085c70a82153c22d807106c90476002817d0356006c9cd8ebf01a2089a08ac1df0009022e5158200800b001423380aa800b021c08a808b005a02acad392db0366037ca30801b0cde001208ac0ab005a037c6c1408b805a02acad380c1015648ec059802d0156037c886957d091a0264045808d0c66547c33e85ab09221352045c44d274a129c02e4071822a0232012c02500e22932040c02d00b3048c02c940b00a9016608e80592afa02aa02cc12300b202043a680ab2b4e022c060412382460304ad380aa8247048c02a93990155048e04c811d033a02acabe8080823b0474046854901560264ad39399018201540cb84f70e7e1d0c057411da6be02aa045c4970115046e035856c822b065c0ca41138352049a088c1912b9504262418098820f11ac2328c2e820b152c39340f599fa0bba079c04327d10006000815a81e30004ab540ed800239ca075c0011e5903a60008f1881cb00041b040db80023c0a067c0011dfd03060008ef0817b000477a40b980023cfa05bc0011de502ce0008df0815f000478e40ab80023c3204cc0011e2102460008ef6811f000478040898002062a043c0011e3502060008f0e80ff0004792406d80023c5a032c0011e4d018e0008f3280bb0004789405780023d3a02ac0011e15012e00080e8808f0a5c4ac8402806f10240d08344805b00040bb402781a249c40d38410802b154c0e884b7003202842d483e11112063c0768023091a51741e4876e801b036426b4005a74a55c48bf945b01be55f48ac872f031e13d49f782bf0586088401640038aa21cc40df4001800600047f8800100ae01540028e190afa3f52000c00300ae003402a80050002121c06f95a708de4e0c26b85ab002a00dc2028415004e189c02e8fbf117e214cac58062804f003400095a71c4a009c80a902b26121134046804b2afa011a02ec4050c4e17447df8e171fb63d7c42980b2806f150c006800101be135c2d595a7094a00dc2e388d10012402c8078f65200a532c0de8893011a08dcabe8ff6806f0194000800d00ba189c01b405d81be1d0c886900e806f150c006800101be129401b8fe52032101c02e40378d3a00da032c00d0002037c886900a806f55e434288be802b3f7c81190271ed6189c3a1869d026e4434804400380ae003402a84a5000a000c000848701724634ab382910c6601b49d2929d09ae11cc2d5807f2b4e4b6ca30917f032219a401b85c70e7a019400a900918f23daa032c08f1c3900562a18001001a4b6c0c895a7090e02e40328081201e005436f85f08103067c20688de80ff3fa470c8fef05563fd47f58761089a33a4633406d8002003406f8fe91c323fbc032806c80c7403c8278f7080af003402a800500024e64a058057011a018cab380990b5638640898fee80c702342a48001001a4e6402a84a5000a3fa47f88e190c5a101435b405780c6015c006940b00024e6402a84a5000a3fa47f88e190c5a046a031c0570a86003400084872732502c02a84a523c63b3404c81910b563fa46e58f6080af00340008487273229f47f740558006000400680551fc64e647f9405580063fcc02a812500060034000848701be569c7b7805720524b6c6c18191204a128c2a18dcb0b56135a02bc003001a0004ad38f6f01be01540928405287a18b44298fbf0232409202ac003001a00049af8ff2804f3fc4ad38f6c801310142039004800b00049e0800c80030204006800500020024753951701110026202800d000a009c00180011d523aac3138fbf117e3a7408180871d59001604880570c4e1294002806300ca000402a8ea701563a82002c00d00c6000402a847f0122009c25485b514fa11a4004871b0e2e015c040807f016e146458a8c010009020602a80011d4101fe252800d095200fc22693a70f7a214c99980bf083608cc2e3861d0be60c8c21b88610376088caf385610ab644a46544009801a02242da8a7d136611a425480630002015423f8027000602bc05e807f0012576c06085c71daa3b7401f844d0101002625485b514fa11a40578119064a0c5c0e983a92bce0adc12883e110261cb40b4853f001208a41dd40c1801a000c02a8089000211fc05e807f095216d453e8469015e26cc85295db0752171c18c80c10376168428a954b227e0c32060c4a500c6024402a800115ee1f4c416958b1dae0cec76f407f895216d453e8469015e26cc28c8b1500fe4d8c2cf81d30ede576c362913e817b003425485b514fa11a405780b9017a02dc28c82c5162902f602b808d080e024431384a50af2018c02a80010a924a144188ea1076a3ab43df886110a611343d7869d0e26106c88c8cb0816f000475140af8a3604f4370407d86360c9c03e842e815713943ed8ad8812300040138ea880ab009c0008ea900ae0034b148627094a003424180010122150c02a84a71d5a1a743b085af015621d444f93bf0b1501560488543001a0004a058ea31d36101c02a40ab912622fcac58c651e0902460008ea6804f009c044c0011d39020638e80be804f009c02bc00100063aaa013c00d2ace0004753805700023a8c0408633094a000492180271d4102060008afd1d36490c3e990ef0caa07a474f40638002) (ReplayFast.packedGroup 6 0x150c2b88893112e21d442b858f0282126c840405d8002036402b8915095a0c8402c831d0d661afc382932f02aa57aa02cc331214a08aa006c00d0001015e00084ad0906134a02ac00100ee072c063405380020364256829d039e032a028d1c30001013e80680932051012e802809320290126ad08a83145501167f8803b84fa3a72016c00103a2154c0c784b7136e2a84124817106e1009692080008043000413c80f2803f036408c40058142000601680050002165c0554001815600b400292cd0132020407680410cf200b40008915000a013c02e4005803e001401695170155007e0168005000201042da801f28360da405a806301d9007e167802c800b007c04c800501da01b40108041004a030405581a1005a150c26b85ab0076067a012c02d0042010407080aa80430014076802100c6008400280ed017a04c402e4005804200940368005005a011406f80bc808b0b9c0164005800a012c0164005805a13fc02480050082113427b80af0cda03a2010c051005a009485880ed0b4612ac3308915248e2144303807d008a07cc35880b30042110418b894b07ba06c410481070c7e284c38b8e650c32029c12893f102561f2c11a83892206028c7ff4051804a00b42f6802d004a24548a8802d090e168c25586610c0e2fd41899417088215ec2938348808b491c01684ab000a18e49d2939f013a00b2012c06d003e011402980990002150c02b80ed004a00b424281a101c24a6402f84911b95009602b80ed034200b400080e100aa014412790d9013605340124055834213dc02a86e501d1015e01680bb0001014e022806d003e00b4048805301da001402c80ce80a700b400080db011e0384029944f00e9014e03480ce808b01b400f8053018201fc000802d0a860114076848722a20374058805f03220ee444995bb080a150c02b87010171011627b81a101d20114043405380da007c05e807f000a03b427b80528077171c081401f80da007c016803b000207d402e403b8076007c02e404ba162019201dc4450059007e016804b007613bc00f80ed216202aa00fc543082a007c2d593230181017e2d5812309a1012e02580ed005a001402c80eb005a0004218845e809700b4025940b00aa030404380e90a860a0c306404b805a120c025927280a7150c06093230b5e02ba025c053000100ee01683f3000200ec24d8407005a120c2a180db084e4de454885c701da017c2f180b7019e0a0c3a181c4807700b41f98483084e4de420a801f0b5603b4020803b0bc602bc04a80e8803f00b4255801e800302bc000808101da09f404380010d3a1d0c31380410102588c076401f8212133a000c14501d20204000804b003e0392025c54301da482487b808909de56dc025401f8002105407481450af204fc0254001828a150c2bc80e9008202040768039010e121448a81490296000426980e30132018cadc866101521cf48b4815101e2030409782dd003e0fc2054c039270a56ec3e280a904ea0152000c08101d224540a580ed0082129c000809900c719e402e40018082021c04080ed01d2051448a814b22fe179400084a70a8627043e287cf2b760c54031414b8bc645fc23b85e325b214b430c87092add05262d5812325b10516074806d2ace00b2040c081000a03a20a1c5430cb104f69f08186808b150c2508627080a011427294fd08c61f3c42980ad0ca6107a09dc31d065a098499740e78e8618b413e93e90f9a1f2c463910301cd04ae133881e8243028425681be823f0cbc18e8329065a1b04382932f2bd6179413040f3808a02b413487cd0f8a0a1c3d890c502f2032a073c577023e196a05ac1092a6502ce01c80408117022c154404387aa0e9c14540418082389c09e82db016612b409593191bb9010670c80b300820b6c06c84ad0542032c0e88e230286389431693d31c3e50144498cdd19b60c845619627026a387470d92cb027637fcad38ddc80830b6c0598e1901b24f4c70f8407095a0a8406583210082385c0908ddd0086050c7128277011a337466d80e70a9203cc39387c50936159471180b51c35048616d80b3095a0b5470c4041811a050c71280b305b605246ee80e70082387402281208083050c71282db016605246ee8041024307ac0a2404185b60104090414981a6587a0a2c1431c4a09f416d80ad0f96440ca4585ab027a135a0a1c0b30a463862095c13d05b602cc2568cdd19b6050c71286271c5204ac34e81991a1e262470b8e191c360c843f24143827a0b6ca4680b2813f1dbc0eb809e827b0b6c09e80b28257388c70c85430c4e0b6c05984ad01b238a434e87430ec216bc467807b1c3e5014095413d81b2386209cd1c10b1504de25680a1186213340db412589361c9a091c123095a04940574131889a4682095c8bf2245049608e85af024612b403641238bbe047625b84a9005904560078005231a03440988070800f4634003401587ca043a003c007000a00540ef843a802b12343a7863d0cd1001e002801501a6001c23993a4813f0f940654015800e18e431280050876027c038806f000a08ec16d8b1f085a0d9401f83450c9a13dc24e806b089a459c33e850b002a023204fc00500f62384038c13f066d001e002848d022a10ec0038cfd248244b428b866709b604fc2114007800a08ec16d8b1f0032123404f811d0cce))) (q (q (ReplayFast.packedGroup 6 0x8bc01b806d22d604345d94043800a0d940058d7b005e029400685c702561bdc07b80370362010c19b401d80020074a5982a5002e31ba00ec001054212dc19c824912ba0cac03c894f0abe007463740358002096c15082bb0002096c38d83170636007c6bd800b096e0fdc9ae80350c42576c30085e700c20bfc29d85150b2a284c02d4061800245bc210834c806b000400f83f7005e0294223800d08a20c5c9ae825b018a01041b2803509de06d419f850c806b000400f8d7b00160fdc18b935d068e018c1b2802f014a0034228825b0e360c6418d92410a4628dc223860f006a008c00b8129037201b45d68bd5021a2f3201ac001003e00bc0528523001a114421d800b1af60a8425b8b3328d6016c320803500c2284c3aa8a23035e0e22030c02f014a003435c8065020100d60008005005e029400680c5006a0184032c1b5024d018e000825b0e360a8425b80d50b9229648fb8b33142651ac02d40538002007c0058d7b05b1007e00f8000808719d46058c11181100be000802f2b62010c0178053090a3aa2029c00121d600ba021c001005e0364021805302323a9a02fc77d0001016e02d80008087000401780d9095a00342bc804300f623fc20881472259010e02980431d45016e150869680870004017962700a603140208043089a3a82021c001005e589c0298ea1000200bc2bc80d909ae16ac029849b080e016c2a580c5008200fca8f8ead1d061d0c02181f716964e2c74d8e9f112613bc0888c3680b70034046405980020364256800d012e4e52029c053005d010e000827703ca0364256800d250653241438233272a0b0406580772bc100be204800101a200bc006804309660c846bd807b03b900be000802f00dd010e017802500de0002017c0011af60a52016c10b000100ae18d9214804f113c0138cbb0efe32da013c7790f1632e2006c0050002003401384b703a2154c920802b00320a845738b332912008c0c4805906ca123c17a804300b600b43b5802f06ce16a43ac85270489016e006806880b300040e882a11666005c0068d7b0aa612dc4db8065019203bc34b82a500b500c6920806e80570004013924100f9009e00685b7004e02040fd8336804f0004006803100ba009c03985df1af6031402083730812150c033843b07ea0fdc02c802b00fe182c61c402b8002017c1988ac308e203f4015806280bb017400040598002003406280410bbe10241b9854300ce10ec1fb8d7b05320ad402c800b1585019e01c81a50bde19641e140318002009c039800d0bbe16dc6bd84b900320a84158806508ae00c434986970c1211ac033807480d30b941e18069080501d6000800d1af62b0c19883f507aa524469f4067801a0c5c1fb83470eb210ec1458387088e09ec21a4031800200140068d7b05420ac425c806500322cdc48283db02a6023c852810f07ee0d1c247843b070e019c2f5820c804f00040068d7b052a0004068800d022a01cc2db8d7b001601fc259807b187244b428e88f711fe0c840ac8b110c0600c41a88353040e306c29f8027042501ce00683730002003400585b71af601cc12c8c39225a147430580750ee60cc438d808680eb00040068d7b062e0a743574073801a0cdc006800b00e6177c2db8d7b03f602241c685bb124a190c96e872900ea0c9c378853881130004006800b1af61c5c044890501221db43b88075039e1b2407f4091920a1c6c006800b0aae018c81a807f011f0004398800d1af612e458287690c12017a044c00d0b6e177c2788001001a16dc2ef807301120314020808512e6175430a82b30d2601fa044cbbd17721e1c5df40738002003403982a100de000400685b700e60a849db912d0a56021e1c68336810300341b94073800200340628081010e14ac039912d00dd021e00085df0b6e16ec1c681fd25ba24943948b33064e0c5c00c8753002e05a43ac86f10de61622040c00d066d01fe000807d801a01ba039c0010a620314295853506b200340058d7b097201940b48717142601d434b876900e501d600086cf14261804582406d87660c0c034c001018a57cc020406580020c6c19381cb12b90166000800d00b1018e00081cb295d017e0008ac312b9002e00080f5001609bc1fd405d81ea002c1fd405991fe01ba02ac001122a12b406c83210c5e13ca006c001095a036498c800c80a756c4000400d8002017c02e8915095a036402a805100a60c84006805919fa44b447f876327a60cc429085290a4e4edcb1390a50062018c03283f724da0d6c175954e80cb4df43ac83d080c703e4031812d13be4df45bc903b08964fd434e85d880c70ba408940598002018c18e8915095a036402a805306420b6402c40638002245425680d900aa0144029832106621c2435986bf0e0a589c99781550c31017e00080d9095a074444485b505be032c39a82a12301017600080d9095a4c640008915095a036402880530642015c02e9241225a135c2fa876327a6142c29385ab276e408c2a1805f1dd63bb40318ed280bf40ac2a1805e80c718cc3b084a1080a04e202fc001018a010401c83e30cb20fdc7ff405d8002036402b8915095a0154028805306420314020800d0b5616d402e92f905420ac401180cb0662429426983b1169e06ec38d813508d211ac2e3869726c225b43af961d0a76063427781912046) (ReplayFast.packedGroup 6 0x1e1ed834f006100060078005003600040068019000e01240d292fb004a1f2c01b91030902008a003c001000e003c0028001002e004496c85ab008e00544288035001a006c00c84050942150cadc800b004203e40d4801d0c6647040294021801e0014000801510a200d4250801b00320dec0064011801e001401c801b0032003401f8aef0f8a000400a8851006a0034202922d000f009401b4005800200544288004800300040078011000e121c88b8017001a4e9402b8759172e113401540038006016a00fc5930b32010c00f40118032001c01580a50042003c0228001801e006c0088001000e00ac010c00d089a00e4010803b0f5900860068039004208cc01d8a848043003c00680390b8e1134474802100d600fc0118743004e00dc2da802d25f614343e687c50f9213bc422885f0f821ebc0a693570a6e0b5c179850b009209f43ac8439074632a43ce823c805b064401e8150804f00342a185af194619648b484ef00660122003c00700150006003800b000208cc0068011001e00fc202802b089a2b3c08d87bf0f7a171c28f8a7f0d4e00d497d90df093a158c41886250bed000600780230022003401f801725b216ac02880490002012c2a086588003003401f80110046003cab3801725b216ac024802f089a020c02c8001004e14cc296871b005a18742e385e50d52537c8e9402f828600ba028c02b01060164008800d089a0174006844d0106003c02c801725b2559c0118011122a0004013852d0a4e1c5c016861d0b8e175c8e9815105ba045a016c717001e005c96c85270a5a020c02c8485122a184407d4027801e005c48a86210752188c013832b06320c9411686050bc201445f5802c80bb003cab3800d122a012c24c860100ba188c2e385e123a62fac0a8405d8c22147a008c00f00360062003c00d002200ac2268006802300ac007800d026200641678036800f003401f85430056126c008800d2326214c27b8405260e091c0d08019000e2d2c01c40118b5e008a006c00d0022003a022c017274900260048044800304dc000405b813e000202cc009023d0016004931b0001000e002800280af00240fc4055800a06da029c6c3000100ee004803a80a300141a0404f82b20002025c2e1000101260048fe6808f30e40004043800a0a3a01ec9c3000100e60048ff0806f00247f7403580123fca007c009001d00c600483fe805f002482f402b80123faa014c0d7000100860048fd4803f032c000401b81a6000200bc4ad0001005603d800080230024000801100ae034c74e4011a816000400484ad0906133c2d580150022171c20a803d1fea3f547f881a117c500562f180108027001400085b9002a032a008c00909063a442808011002613ec9d188d1259a4b947258001000a12b42718915099e14b400b8009000204ec30c860114262fac090401783623d545ec8bdb17ba2f7c3c5902a8027147c008c00900223a4427d850109064e8c48a92e50276473a008c0011d22120c25684cf0a5a188c00280010012120c2158017095a00a40668e910a02133c2718a7d026e14b400984fb00364e8c966891525ca08a4494813b0c32004411282610056008400f82928053000400484831d2212b4267852d27464b9431195a11455008e0048ff48043000400e80cd039e007c00483bf24ee0f0200fc00505ea06142e086ce803b000400480c3045a04f2009c00100123a44241842b002e12b426c8c1d0a5a0074009861e803b000400484830856005c26c93a325ca012200cc0091d390046748852d0022188a009d1651329004600280090002120c74892cd11a206c40dc84ad0a02138c29684fb0856005c9d1891525ca24a4ad08229000a0004004870907760c2c17a80cd0ba6022a006c0091fd1002e7b08009800200240068373001600c2006c001001215e400683b7003201bc00e8070801b00040178645001a023400480c5008211544e0862d0f9a1f143d88e430c9a0964216952b00260044925828703aa280200ec001000a00348968517248212cc004805d122a122409985e306de198a004c0012c4e000400680d900be00240468051003a007c2568915018a010401780390052012c26984d708d616ac011804f093a00d4962900b204640ac2a581750ec256ec01086331eda3ea43e288531ffe06ec05680bf0196031ca9885c7053a01dc12640358002003404680c5008200bc01c8093201205440824029800200340468051003e036402f80c5008200bc01c8029006a404c8029019033616bc073403580020314020800d01b2017c02880290012023400f802f0072113480481510a960492014c40b2015008e00084ad0542016402d401d800212b406c93a5065e0ca435f86b3265e055402a400b8002007c0058d7b054200d400e82a5160a182419c401d8002007c6bd800b006a0074150852300460ce412481e70c1200a42fc861c80530004150801f001635ec01a802306721824124863f0c821b3c38b86208047000431f864108f611ac00f8d7b001600d400e83652482014c1508523096e003419383250ed652cc0eb8023002e23942d488290a2a148429386cf0086188c11982b704a20fa41ba8047005213b4094402980020d9401780a5001a031401b81b1066e2fcc1c880290f3209543278bdc808f00bc052800d008e09141d781570b36)) (q (ReplayFast.packedGroup 2 0x1c0018012800f2dd40078485000e2db43cc879316ee268c5bc4007801e005c003800906a22d4c5b28b6f010a0072001c017000600440064009809e00c2002c00f0012006c0058005003100060008014803b026c0204019809a010200ac0290081000e00180548023047400f400d802e1352005c01b2179) (ReplayFast.packedGroup 1 0x11800f0002003c00180450009000e0018b7b000e2db43c38b74800f000c5bd800f002e00241a98b770efe2dd2001c00f002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43124 : (runProg 6 (evenMask 217) (s43124,get4 s43124 0) p43124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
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
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h46 h52 h80 h85 h86 h100 h108 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R (R Z7442 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z907,Z4310,Z907,Z907⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5155 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2621 116),Z6750,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z139,Z3694,Z7738,Z139⟩,⟨Z1113,Z4488,Z1113,Z1113⟩,⟨(R u101 Z1904 101),Z5642,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2829,Z6901,Z2829,Z2829⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1357,Z4646,Z1357,Z1357⟩,⟨(R u108 Z2157 108),Z6060,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7051,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,⟨Z1504,(R Z4831 u8 8),Z1504,Z1504⟩,⟨Z2388,(R (R Z6329 u16 16) u80 80),Z2388,Z2388⟩,⟨Z3270,(R Z7228 u24 24),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3525,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z967 91),(R Z4360 u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1755,(R Z5294 u120 120),Z1755,Z1755⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R Z6785 u16 16) u80 80),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3752,(R Z7816 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z4526,Z1184,Z1184⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2867,(R (R Z6936 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z505,(R Z4006 u8 8),Z505,Z505⟩,⟨(R u91 Z1384 91),(R Z4680 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z6134,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3111 57),Z7084,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4162,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1525,(R (R Z4890 u8 8) u120 120),Z1525,Z1525⟩,⟨Z2430,Z6362,Z2430,Z2430⟩,⟨Z3290,(R Z7291 u128 128),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3601,Z7523,(R u1 Z40 1)⟩,⟨Z1016,(R Z4406 u120 120),Z1016,Z1016⟩,⟨(R Z1812 u100 100),(R Z5452 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u101 Z2740 101),(R Z6827 u24 24),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3811,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1252 u120 120),(R Z4560 u100 100),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2028,(R Z5848 u120 120),Z2028,Z2028⟩,⟨(R u121 Z2938 121),(R Z6974 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4036 u8 8) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R Z4716 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R (R Z6233 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u46 Z3166 46),Z7147,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z739,Z4202,Z739,Z739⟩,⟨(R Z1551 u86 86),(R Z5063 u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u121 Z2525 121),Z6564,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3353,Z7359,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3644,(R Z7658 u24 24),Z87⟩,⟨Z1036,Z4444,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z5535,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2796,Z6860,Z2796,Z2796⟩⟩,⟨⟨Z398,Z3837,Z398,Z398⟩,⟨Z1329,Z4602,Z1329,Z1329⟩,⟨(R u57 Z2074 57),Z5990,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2955 57),Z7011,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z605,Z4080,Z605,Z605⟩,⟨(R u21 Z1456 21),(R (R Z4774 u8 8) u100 100),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u46 Z2335 46),(R (R Z6305 u16 16) u80 80),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3219,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3219,Z3219⟩⟩,⟨⟨(R Z775 u80 80),Z4270,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1592 91),Z5115,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2578 116),Z6720,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3412,(R (R Z7408 u16 16) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R Z7448 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z929,(R Z4326 u86 86),Z929,Z929⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5187 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2627 116),(R (R Z6764 u16 16) u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z163 u8 8),Z3718,Z7746,(R Z163 u8 8)⟩,⟨(R u21 Z1160 21),Z4502,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1937 101),(R Z5671 u100 100),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2843,Z6907,Z2843,Z2843⟩⟩,⟨⟨Z471,(R Z3978 u8 8),Z471,Z471⟩,⟨(R u27 Z1366 27),Z4654,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2168 u110 110),Z6066,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7063,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z666,Z4134,Z666,Z666⟩,⟨Z1508,(R Z4852 u8 8),Z1508,Z1508⟩,⟨Z2401,(R (R Z6338 u16 16) u80 80),Z2401,Z2401⟩,⟨Z3274,Z7239,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7486 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u91 Z977 91),(R Z4368 u86 86),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1760 u100 100),Z5366,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 Z2706 37),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3763,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),Z4534,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1986 101),(R Z5772 u100 100),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2918 57),(R (R Z6943 u16 16) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z509,(R Z4014 u8 8),Z509,Z509⟩,⟨(R u91 Z1389 91),Z4688,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2256 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3132 121),(R Z7110 u24 24),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z703,Z4170,Z703,Z703⟩,⟨Z1530,(R (R Z4900 u8 8) u120 120),Z1530,Z1530⟩,⟨Z2434,Z6372,Z2434,Z2434⟩,⟨Z3320,(R (R Z7297 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7531,(R u1 Z44 1)⟩,⟨(R u116 Z1022 116),Z4414,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,(R Z5462 u86 86),Z1817,Z1817⟩,⟨Z2755,Z6837,Z2755,Z2755⟩⟩,⟨⟨Z349,Z3817,Z349,Z349⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4572 u100 100),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5869 u120 120),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2942 121),Z6990,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4044 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z4724,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6245 u24 24),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u46 Z3175 46),Z7164,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z747 u16 16),Z4226,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1558 27),Z5076,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z6590,Z2547,Z2547⟩,⟨Z3375,Z7368,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R Z7679 u24 24),(R u1 Z91 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4454 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1891 101),Z5571,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6876,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z3845,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1345,Z4612,Z1345,Z1345⟩,⟨(R u121 Z2102 121),Z6030,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),(R Z7030 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4088,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1477,(R (R Z4800 u8 8) u86 86),Z1477,Z1477⟩,⟨(R u46 Z2342 46),(R (R Z6309 u16 16) u80 80),(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨Z3252,(R (R Z7194 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4278,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1603,Z5127,Z1603,Z1603⟩,⟨(R u116 Z2582 116),Z6726,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3432,(R (R (R Z7424 u16 16) u24 24) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3509,(R (R Z7453 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z933,(R Z4336 u86 86),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5191,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2675 116),Z6771,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z184,Z3724,Z7773,Z184⟩,⟨(R u21 Z1164 21),Z4510,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1958,Z5735,Z1958,Z1958⟩,⟨(R Z2853 u120 120),(R (R Z6917 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z480,(R Z3986 u8 8),Z480,Z480⟩,⟨(R u27 Z1375 27),Z4662,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R Z2194 u44 44),Z6093,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3074 u52 52),(R (R Z7072 u16 16) u80 80),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z671,Z4142,Z671,Z671⟩,⟨Z1513,(R (R Z4859 u8 8) u100 100),Z1513,Z1513⟩,⟨Z2407,(R (R Z6342 u16 16) u80 80),Z2407,Z2407⟩,⟨Z3278,Z7255,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7504 u24 24),(R u65 Z32 65)⟩,⟨Z985,(R Z4384 u100 100),Z985,Z985⟩,⟨Z1765,(R Z5431 u86 86),Z1765,Z1765⟩,⟨(R u37 Z2714 37),Z6801,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z295,Z3783,Z295,Z295⟩,⟨Z1232,Z4542,Z1232,Z1232⟩,⟨(R u101 Z1996 101),(R (R Z5783 u100 100) u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z6948,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4022 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1393 91),(R Z4696 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2265 108),Z6197,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3142 121),Z7118,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4180,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1538,Z4914,Z1538,Z1538⟩,⟨Z2443,(R Z6473 u24 24),Z2443,Z2443⟩,⟨Z3326,(R (R Z7304 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7545 u128 128),(R u65 Z64 65)⟩,⟨(R u116 Z1028 116),Z4426,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1831,(R (R Z5472 u86 86) u100 100),Z1831,Z1831⟩,⟨Z2768,Z6845,Z2768,Z2768⟩⟩,⟨⟨Z382,Z3823,Z382,Z382⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4580 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2059 u100 100),(R (R Z5894 u16 16) u80 80),(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨Z2946,Z6996,Z2946,Z2946⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4052,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),Z4732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),(R (R Z6293 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,(R Z7171 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z765,Z4248,Z765,Z765⟩,⟨(R u27 Z1566 27),(R Z5091 u86 86),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,Z6624,Z2560,Z2560⟩,⟨Z3382,Z7390,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3665,Z7688,(R u65 Z116 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4464,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5601,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2807,Z6885,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1349,Z4620,Z1349,Z1349⟩,⟨(R u46 Z2122 46),(R (R Z6042 u16 16) u80 80),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2978 121),(R (R Z7038 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z630,Z4102,Z630,Z630⟩,⟨(R Z1495 u85 85),(R (R Z4804 u8 8) u86 86),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z6313 u16 16) u80 80),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R Z3260 u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,Z4288,Z883,Z883⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5138 u100 100),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2592,(R (R Z6733 u16 16) u80 80),Z2592,Z2592⟩,⟨Z3439,(R (R (R Z7431 u16 16) u24 24) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),(R Z4348 u86 86),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1733 u38 38),Z5230,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z191 u100 100),Z3746,Z7789,(R Z191 u100 100)⟩,⟨Z1180,Z4518,Z1180,Z1180⟩,⟨(R u37 Z1962 37),(R Z5748 u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2857 u120 120),(R Z6931 u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z491,(R (R Z3992 u8 8) u86 86),Z491,Z491⟩,⟨(R u91 Z1380 91),Z4670,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),(R (R Z6111 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u108 Z3094 108),(R (R Z7079 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z679,(R Z4150 u100 100),Z679,Z679⟩,⟨Z1518,(R (R Z4867 u8 8) u100 100),Z1518,Z1518⟩,⟨Z2418,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2418,Z2418⟩,⟨Z3282,Z7269,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7513,(R u1 Z36 1)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4396,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1787,(R Z5441 u86 86),Z1787,Z1787⟩,⟨(R u101 Z2729 101),(R Z6820 u24 24),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,⟨(R Z1248 u86 86),Z4550,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u101 Z2000 101),(R Z5787 u100 100),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),Z6954,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4030 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z4708,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2272 108),Z6204,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3150 121),Z7137,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4188,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R Z1547 u86 86),Z5005,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u57 Z2490 57),Z6538,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3337,(R Z7338 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7647 u24 24),(R u65 Z68 65)⟩,⟨Z1032,Z4434,Z1032,Z1032⟩,⟨(R u37 Z1879 37),(R Z5493 u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2777 u38 38),Z6853,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z389,Z3829,Z389,Z389⟩,⟨Z1319,Z4590,Z1319,Z1319⟩,⟨(R (R Z2063 u100 100) u120 120),(R (R Z5969 u16 16) u80 80),(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,⟨(R u57 Z2950 57),Z7004,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4066,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z4758 u8 8) u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2325 u110 110),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7179,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4258,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1585 91),(R Z5096 u86 86),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2570 116),Z6714,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3388,(R (R Z7401 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7703,(R u65 Z126 65)⟩,⟨(R u21 Z1103 21),Z4472,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1899 101),(R Z5616 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,Z6892,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,(R Z4634 u120 120),Z1353,Z1353⟩,⟨(R Z2141 u44 44),Z6047,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2982 121),Z7044,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4114,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1500,(R (R Z4811 u8 8) u86 86),Z1500,Z1500⟩,⟨Z2382,(R (R Z6317 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3266,Z7206,Z3266,Z3266⟩⟩,⟨⟨Z898,Z4302,Z898,Z898⟩,⟨(R Z1654 u128 128),(R Z5148 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z6738,Z2613,Z2613⟩,⟨Z3446,(R (R Z7435 u16 16) u80 80),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u1 Z5 1)⟩,⟨Z908,Z4312,Z908,Z908⟩,⟨Z1659,(R Z5156 u100 100),Z1659,Z1659⟩,⟨(R u116 Z2623 116),Z6756,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z141,Z3696,Z7739,Z141⟩,⟨Z1114,Z4490,Z1114,Z1114⟩,⟨(R u101 Z1932 101),Z5656,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2830,(R (R Z6902 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z459,Z3891,Z459,Z459⟩,⟨Z1358,Z4648,Z1358,Z1358⟩,⟨(R u108 Z2158 108),Z6062,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7052 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z656,Z4126,Z656,Z656⟩,⟨Z1505,(R Z4842 u8 8),Z1505,Z1505⟩,⟨Z2389,(R (R Z6330 u16 16) u80 80),Z2389,Z2389⟩,⟨Z3271,(R Z7230 u24 24),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3536,(R (R Z7480 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),(R Z4362 u86 86),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1757,Z5297,Z1757,Z1757⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R Z6788 u16 16) u80 80),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3754,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨(R u37 Z1973 37),(R Z5760 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2873,(R (R Z6937 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z506,(R Z4008 u8 8),Z506,Z506⟩,⟨(R u91 Z1385 91),Z4682,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),Z6138,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3112 57),Z7085,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z690 46),Z4164,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1526,(R Z4893 u8 8),Z1526,Z1526⟩,⟨Z2431,Z6364,Z2431,Z2431⟩,⟨Z3317,(R (R Z7293 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,Z7526,(R u1 Z41 1)⟩,⟨Z1018,(R Z4408 u120 120),Z1018,Z1018⟩,⟨(R Z1813 u100 100),(R (R Z5454 u86 86) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2748 u85 85),(R (R Z6828 u24 24) u128 128),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z4562 u100 100),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R Z2032 u38 38),(R Z5849 u120 120),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2939 121),(R Z6977 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4038 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z4718 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6234 u16 16) u80 80),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u46 Z3172 46),Z7149,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z742,Z4210,Z742,Z742⟩,⟨(R Z1552 u86 86),(R Z5069 u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u121 Z2529 121),Z6570,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,Z7362,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R Z7659 u24 24) u128 128),Z88⟩,⟨(R u21 Z1044 21),Z4446,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5546 u100 100),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2800 u120 120),Z6861,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3839,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1330,(R Z4606 u120 120),Z1330,Z1330⟩,⟨(R u57 Z2076 57),Z5996,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2956 57),Z7013,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4082 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u21 Z1462 21),(R Z4777 u8 8),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u46 Z2336 46),(R (R Z6306 u16 16) u80 80),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨Z3233,(R (R Z7191 u16 16) u80 80),Z3233,Z3233⟩⟩,⟨⟨Z830,Z4272,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5116,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2579 116),Z6721,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3415,(R (R Z7409 u16 16) u80 80),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R (R Z7450 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R Z930 u86 86),(R Z4328 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5188 u120 120),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2630 116),Z6765,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3719,(R Z7747 u128 128),(R Z164 u8 8)⟩,⟨(R u21 Z1161 21),Z4504,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1938 101),(R Z5689 u120 120),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2847,Z6908,Z2847,Z2847⟩⟩,⟨⟨Z472,(R Z3980 u8 8),Z472,Z472⟩,⟨(R u27 Z1367 27),(R Z4658 u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2170,Z6067,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7068 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z668,Z4136,Z668,Z668⟩,⟨Z1509,(R (R Z4855 u8 8) u120 120),Z1509,Z1509⟩,⟨Z2403,(R (R Z6339 u16 16) u80 80),Z2403,Z2403⟩,⟨Z3275,Z7243,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z29 65)⟩,⟨(R u91 Z979 91),Z4370,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1761 u100 100),(R Z5381 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u37 Z2708 37),Z6795,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3775,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z4536,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1987 101),(R Z5773 u100 100),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z2920 57),(R (R Z6944 u16 16) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z510,(R Z4016 u8 8),Z510,Z510⟩,⟨(R u91 Z1390 91),Z4690,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R (R Z6175 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3136 121),(R Z7113 u24 24),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z705,(R Z4174 u120 120),Z705,Z705⟩,⟨Z1532,(R Z4902 u8 8),Z1532,Z1532⟩,⟨Z2435,(R Z6460 u24 24),Z2435,Z2435⟩,⟨Z3321,(R (R Z7298 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7534,(R u1 Z45 1)⟩,⟨(R u116 Z1025 116),Z4416,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1819,(R Z5463 u86 86),Z1819,Z1819⟩,⟨Z2758,Z6839,Z2758,Z2758⟩⟩,⟨⟨Z350,Z3818,Z350,Z350⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4574 u100 100) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5870 u120 120),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),(R Z6991 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,(R Z4046 u8 8),Z560,Z560⟩,⟨(R u91 Z1423 91),Z4726,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R Z6247 u24 24),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u46 Z3177 46),Z7165,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨Z761,Z4228,Z761,Z761⟩,⟨(R u27 Z1560 27),(R Z5078 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2548,Z6594,Z2548,Z2548⟩,⟨Z3376,Z7372,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R Z7680 u24 24),(R u1 Z92 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4456 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1892 101),Z5587,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2804 u86 86),(R Z6877 u128 128),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z404 u80 80),Z3854,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1346,Z4614,Z1346,Z1346⟩,⟨(R u121 Z2106 121),Z6032,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),Z7034,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,⟨Z1483,(R (R Z4801 u8 8) u86 86),Z1483,Z1483⟩,⟨(R u46 Z2345 46),(R (R Z6310 u16 16) u80 80),(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨Z3257,(R (R Z7197 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z859 65),Z4280,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,(R Z5134 u120 120),Z1606,Z1606⟩,⟨(R u116 Z2583 116),Z6728,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3433,(R (R (R Z7425 u16 16) u24 24) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R (R Z7456 u16 16) u80 80),(R u1 Z17 1)⟩,⟨(R Z934 u86 86),(R Z4342 u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5192,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2677 116),Z6774,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z188,Z3742,Z7774,Z188⟩,⟨Z1167,Z4512,Z1167,Z1167⟩,⟨(R u37 Z1959 37),Z5736,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2854 u120 120),Z6921,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z481,(R Z3988 u8 8),Z481,Z481⟩,⟨(R u27 Z1377 27),Z4664,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2195 u44 44),Z6095,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7073 u16 16) u80 80),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z676,Z4144,Z676,Z676⟩,⟨Z1514,(R (R Z4861 u8 8) u100 100),Z1514,Z1514⟩,⟨Z2411,(R (R Z6343 u16 16) u80 80),Z2411,Z2411⟩,⟨Z3279,Z7257,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R Z7507 u24 24),(R u65 Z33 65)⟩,⟨Z989,Z4386,Z989,Z989⟩,⟨Z1770,(R Z5432 u86 86),Z1770,Z1770⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6803,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z296 u86 86),Z3784,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1233,Z4544,Z1233,Z1233⟩,⟨(R u101 Z1997 101),(R (R Z5784 u100 100) u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),Z6949,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4024 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,Z4698,Z1394,Z1394⟩,⟨(R u108 Z2268 108),Z6198,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),Z7128,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4182,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1539,Z4915,Z1539,Z1539⟩,⟨(R u46 Z2449 46),(R Z6475 u24 24),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3327,(R (R Z7305 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7565 u128 128),(R u65 Z65 65)⟩,⟨Z1029,Z4428,Z1029,Z1029⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5477 u86 86) u120 120),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2771,Z6846,Z2771,Z2771⟩⟩,⟨⟨Z383,Z3824,Z383,Z383⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4584 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2060 u100 100) u120 120),(R (R Z5895 u16 16) u80 80),(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,⟨(R u57 Z2947 57),Z6998,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4058,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),(R (R Z4736 u8 8) u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),(R (R Z6294 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7173 u16 16) u80 80),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨(R u27 Z1570 27),(R (R Z5092 u86 86) u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2562 u52 52),(R Z6626 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3384,(R Z7396 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,Z7694,(R u65 Z117 65)⟩,⟨(R u21 Z1100 21),Z4466,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1896 101),Z5602,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2810,(R (R Z6886 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z417 1),Z3862,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1350,Z4622,Z1350,Z1350⟩,⟨Z2126,(R (R Z6043 u16 16) u80 80),Z2126,Z2126⟩,⟨(R u121 Z2979 121),Z7039,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z631,(R Z4106 u120 120),Z631,Z631⟩,⟨Z1496,(R (R Z4806 u8 8) u86 86),Z1496,Z1496⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6314 u16 16) u80 80),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3262 u128 128),(R Z7203 u24 24),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z887,Z4292,Z887,Z887⟩,⟨(R (R Z1632 u16 16) u24 24),Z5139,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2594,Z6734,Z2594,Z2594⟩,⟨Z3441,(R (R (R Z7432 u16 16) u24 24) u80 80),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R (R Z7463 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),(R (R Z4354 u86 86) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1734 u38 38),(R Z5231 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z6782 u16 16) u80 80),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R Z192 u100 100),Z3747,(R Z7790 u128 128),(R Z192 u100 100)⟩,⟨Z1181,Z4520,Z1181,Z1181⟩,⟨(R u37 Z1969 37),(R Z5749 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R (R Z6932 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z497,(R Z3998 u8 8),Z497,Z497⟩,⟨(R u91 Z1381 91),Z4672,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7080 u16 16) u80 80),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u46 Z680 46),Z4154,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1519,(R (R Z4885 u8 8) u120 120),Z1519,Z1519⟩,⟨Z2420,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2420,Z2420⟩,⟨Z3283,Z7270,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7519,(R u1 Z37 1)⟩,⟨(R (R Z1012 u24 24) u52 52),Z4398,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1788,(R Z5442 u86 86),Z1788,Z1788⟩,⟨(R u101 Z2732 101),(R Z6821 u24 24),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3791,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4552,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2011,(R Z5788 u100 100),Z2011,Z2011⟩,⟨(R u121 Z2934 121),Z6956,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4032 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),(R Z4710 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6225,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3155,Z7140,Z3155,Z3155⟩⟩,⟨⟨Z724,Z4190,Z724,Z724⟩,⟨(R Z1548 u86 86),(R Z5020 u100 100),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u57 Z2499 57),Z6540,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3341,(R Z7341 u24 24),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7649 u24 24),(R u65 Z69 65)⟩,⟨(R u116 Z1033 116),Z4436,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1880 37),(R Z5506 u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),Z6854,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,⟨Z1324,Z4596,Z1324,Z1324⟩,⟨Z2064,(R (R Z5970 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u57 Z2951 57),Z7006,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z593,Z4070,Z593,Z593⟩,⟨Z1446,(R Z4761 u8 8),Z1446,Z1446⟩,⟨(R u46 Z2330 46),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨(R Z3209 u110 110),Z7180,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z772 u80 80),Z4262,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z5098 u86 86) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2571 116),Z6715,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3390,(R (R Z7402 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R Z7731 u128 128),(R u65 Z127 65)⟩,⟨(R u21 Z1104 21),(R Z4476 u100 100),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),Z5636,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2819,Z6893,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z4636 u120 120),Z1354,Z1354⟩,⟨(R u108 Z2145 108),(R Z6053 u24 24),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2998,Z7045,Z2998,Z2998⟩⟩,⟨⟨(R Z640 u5 5),Z4116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1501,(R (R Z4812 u8 8) u86 86),Z1501,Z1501⟩,⟨Z2383,(R (R Z6318 u16 16) u80 80),Z2383,Z2383⟩,⟨Z3267,Z7207,Z3267,Z3267⟩⟩,⟨⟨Z901,Z4304,Z901,Z901⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5150 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2616 u52 52),Z6740,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3447,(R (R Z7436 u16 16) u80 80),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R (R Z7444 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z918,(R Z4320 u86 86),Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5172,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2624 116),Z6761,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z161,Z3708,(R Z7740 u128 128),Z161⟩,⟨Z1115,(R Z4498 u120 120),Z1115,Z1115⟩,⟨(R u101 Z1934 101),Z5661,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2831,Z6903,Z2831,Z2831⟩⟩,⟨⟨Z463,(R Z3974 u8 8),Z463,Z463⟩,⟨(R u27 Z1362 27),Z4650,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2159 108),Z6064,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7053 u16 16) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z660,(R Z4130 u86 86),Z660,Z660⟩,⟨Z1506,(R Z4843 u8 8),Z1506,Z1506⟩,⟨Z2392,(R (R Z6331 u16 16) u80 80),Z2392,Z2392⟩,⟨Z3272,(R Z7233 u24 24),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3539,(R (R Z7481 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z4364 u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1758,(R (R Z5317 u86 86) u100 100),Z1758,Z1758⟩,⟨Z2700,(R (R Z6790 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1194,Z4530,Z1194,Z1194⟩,⟨(R u37 Z1974 37),(R Z5767 u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6938 u16 16) u80 80),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z507,(R (R Z4010 u8 8) u100 100),Z507,Z507⟩,⟨(R u91 Z1387 91),Z4684,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6160,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3118 57),(R Z7108 u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4166,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1527,(R (R Z4898 u8 8) u120 120),Z1527,Z1527⟩,⟨Z2432,Z6366,Z2432,Z2432⟩,⟨Z3318,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3603,Z7528,(R u1 Z42 1)⟩,⟨(R u116 Z1019 116),Z4410,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1814 u100 100),(R Z5457 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,Z6829,Z2753,Z2753⟩⟩,⟨⟨Z347,Z3814,Z347,Z347⟩,⟨Z1254,(R Z4564 u100 100),Z1254,Z1254⟩,⟨(R (R Z2033 u8 8) u38 38),Z5850,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2940 121),(R Z6979 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4040 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R Z4720 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6235 u16 16) u80 80),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3173,Z7150,Z3173,Z3173⟩⟩,⟨⟨Z744,Z4222,Z744,Z744⟩,⟨Z1553,Z5071,Z1553,Z1553⟩,⟨Z2537,Z6572,Z2537,Z2537⟩,⟨Z3372,Z7365,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7662 u24 24),(R u1 Z89 1)⟩,⟨(R u21 Z1046 21),Z4448,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1889 101),(R (R Z5547 u100 100) u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6862 u128 128),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3840,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1331,(R Z4608 u120 120),Z1331,Z1331⟩,⟨(R u57 Z2083 57),Z5998,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2972,(R Z7015 u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u108 Z607 108),(R Z4084 u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1470,(R (R Z4784 u8 8) u86 86),Z1470,Z1470⟩,⟨(R u46 Z2339 46),(R (R Z6307 u16 16) u80 80),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3234,(R (R Z7192 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4274 u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),(R Z5117 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2580 116),Z6722,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3417,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R (R Z7451 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z931 u86 86),(R (R Z4330 u86 86) u100 100),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5189 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,Z6769,Z2639,Z2639⟩⟩,⟨⟨(R Z166 u8 8),Z3721,Z7766,(R Z166 u8 8)⟩,⟨(R u21 Z1162 21),Z4506,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1941 101),(R Z5710 u100 100),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2850,Z6909,Z2850,Z2850⟩⟩,⟨⟨Z475,(R Z3982 u8 8),Z475,Z475⟩,⟨(R u27 Z1368 27),(R Z4659 u120 120),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2191 u44 44),Z6070,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z3052,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,⟨Z1511,(R Z4856 u8 8),Z1511,Z1511⟩,⟨Z2404,(R (R Z6340 u16 16) u80 80),Z2404,Z2404⟩,⟨Z3276,Z7249,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z30 65)⟩,⟨(R u91 Z980 91),Z4378,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1762 u100 100),(R Z5399 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6796,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3776,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1198 u85 85),(R Z4538 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1988 101),(R Z5778 u100 100),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2926 57),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z511,(R Z4018 u8 8),Z511,Z511⟩,⟨(R u91 Z1391 91),Z4692,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3137 121),(R Z7115 u24 24),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z714,(R Z4176 u120 120),Z714,Z714⟩,⟨Z1533,(R Z4906 u86 86),Z1533,Z1533⟩,⟨(R u46 Z2437 46),(R Z6462 u24 24),(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3322,(R (R Z7299 u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7541,(R u65 Z62 65)⟩,⟨Z1026,Z4418,Z1026,Z1026⟩,⟨Z1822,(R (R (R Z5469 u86 86) u100 100) u120 120),Z1822,Z1822⟩,⟨Z2764,Z6840,Z2764,Z2764⟩⟩,⟨⟨Z352,Z3820,Z352,Z352⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4576 u100 100) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2052,(R Z5871 u120 120),Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z6992,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z565,(R Z4048 u8 8),Z565,Z565⟩,⟨(R u91 Z1424 91),Z4728,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),Z6274,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u46 Z3178 46),(R Z7166 u128 128),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z763,(R Z4238 u120 120),Z763,Z763⟩,⟨(R u27 Z1564 27),(R Z5089 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2558,Z6596,Z2558,Z2558⟩,⟨Z3378,Z7374,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R Z7685 u24 24),(R u1 Z101 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4458,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z5591,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6881,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z3858,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,Z4616,Z1347,Z1347⟩,⟨Z2112,Z6034,Z2112,Z2112⟩,⟨(R u121 Z2976 121),(R Z7035 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨Z1489,(R (R Z4802 u8 8) u86 86),Z1489,Z1489⟩,⟨(R u46 Z2348 46),(R (R Z6311 u16 16) u80 80),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R Z3258 u128 128),(R (R Z7199 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4282,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5136,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2584,Z6729,Z2584,Z2584⟩,⟨Z3436,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R Z7458 u16 16) u80 80),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z935 u86 86),(R Z4344 u86 86),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1712,(R Z5210 u86 86),Z1712,Z1712⟩,⟨(R u116 Z2682 116),Z6776,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3743,(R Z7775 u128 128),(R Z189 u100 100)⟩,⟨Z1168,(R Z4514 u100 100),Z1168,Z1168⟩,⟨(R u37 Z1960 37),Z5737,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2855 u120 120),Z6922,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z484,(R (R Z3990 u8 8) u86 86),Z484,Z484⟩,⟨(R u91 Z1378 91),Z4666,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2197 108),(R (R Z6109 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7074 u16 16) u80 80),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z677,Z4146,Z677,Z677⟩,⟨Z1515,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1515,Z1515⟩,⟨Z2414,(R (R Z6344 u16 16) u80 80),Z2414,Z2414⟩,⟨Z3280,Z7263,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z7509 u24 24),(R u65 Z34 65)⟩,⟨Z992,Z4388,Z992,Z992⟩,⟨Z1773,(R Z5436 u86 86),Z1773,Z1773⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6804,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z297 u86 86),Z3786,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1235,Z4546,Z1235,Z1235⟩,⟨(R u101 Z1998 101),(R (R Z5785 u100 100) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z6950,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4026 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z4704,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6202,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z3144 121),Z7129,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4184,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1542,(R (R Z4956 u86 86) u100 100),Z1542,Z1542⟩,⟨(R u108 Z2466 108),Z6496,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3331,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7643 u24 24),(R u65 Z66 65)⟩,⟨(R u116 Z1030 116),(R Z4430 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5490 u86 86) u120 120),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2774 u38 38),Z6848,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z385,Z3826,Z385,Z385⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4586 u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2061 u120 120),Z5946,(R Z2061 u120 120),(R Z2061 u120 120)⟩,⟨(R u57 Z2948 57),Z6999,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4062 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1428 91),(R Z4751 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R (R Z6295 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u128 128),Z7177,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z768,Z4252,Z768,Z768⟩,⟨(R u91 Z1580 91),(R Z5093 u86 86),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2563 u52 52),Z6682,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3385,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,Z7695,(R u65 Z118 65)⟩,⟨(R u21 Z1101 21),Z4468,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1897 101),Z5606,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,Z6887,Z2811,Z2811⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨Z1351,Z4624,Z1351,Z1351⟩,⟨(R u46 Z2134 46),(R (R Z6044 u16 16) u80 80),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2980 121),(R Z7041 u24 24),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,(R Z4108 u120 120),Z634,Z634⟩,⟨(R Z1498 u85 85),(R (R (R Z4809 u8 8) u86 86) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6315 u16 16) u80 80),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3263,Z7204,Z3263,Z3263⟩⟩,⟨⟨Z894,(R Z4298 u120 120),Z894,Z894⟩,⟨Z1634,Z5142,Z1634,Z1634⟩,⟨Z2606,(R Z6736 u24 24),Z2606,Z2606⟩,⟨Z3443,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7465 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R (R Z4356 u86 86) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),Z5234,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z6783 u16 16) u80 80),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z193 u100 100),Z3749,Z7809,(R Z193 u100 100)⟩,⟨Z1182,Z4522,Z1182,Z1182⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2861,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z503,(R Z4000 u8 8),Z503,Z503⟩,⟨(R u91 Z1382 91),Z4674,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z6113,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3105,(R (R (R Z7081 u16 16) u80 80) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u46 Z681 46),Z4156,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1520,(R Z4887 u8 8),Z1520,Z1520⟩,⟨Z2427,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2427,Z2427⟩,⟨Z3284,(R Z7271 u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,Z7520,(R u1 Z38 1)⟩,⟨(R Z1013 u52 52),Z4400,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1789,(R Z5443 u86 86),Z1789,Z1789⟩,⟨(R u101 Z2734 101),(R Z6824 u24 24),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3792,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z4554 u100 100),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2016,Z5842,Z2016,Z2016⟩,⟨(R u121 Z2935 121),Z6957,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4034 u8 8) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R Z4712 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6226,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩,⟨⟨Z735,(R Z4194 u86 86),Z735,Z735⟩,⟨Z1549,(R Z5038 u120 120),Z1549,Z1549⟩,⟨(R u121 Z2516 121),Z6558,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,Z7354,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7652 u24 24),(R u65 Z70 65)⟩,⟨(R u116 Z1034 116),Z4438,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1882 37),(R Z5507 u86 86),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2779 u38 38),(R Z6855 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z392,Z3833,Z392,Z392⟩,⟨Z1327,Z4598,Z1327,Z1327⟩,⟨(R u57 Z2067 57),(R (R Z5972 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z7007,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4072,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R (R Z4764 u8 8) u120 120),Z1447,Z1447⟩,⟨(R u46 Z2332 46),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7186,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4264,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5099 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,(R (R Z6716 u16 16) u80 80),Z2573,Z2573⟩,⟨Z3403,(R (R Z7403 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,Z7733,(R u65 Z129 65)⟩,⟨(R u21 Z1105 21),Z4482,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),Z5637,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z6896,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1355,Z4638,Z1355,Z1355⟩,⟨(R u108 Z2147 108),(R Z6054 u24 24),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7048,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4118,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1502,(R Z4826 u8 8),Z1502,Z1502⟩,⟨Z2385,(R (R Z6319 u16 16) u80 80),Z2385,Z2385⟩,⟨Z3268,Z7212,Z3268,Z3268⟩⟩,⟨⟨Z904,Z4306,Z904,Z904⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5153 u100 100) u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2618 u52 52),Z6745,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3449,(R (R Z7439 u16 16) u80 80),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7445 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z924,(R Z4324 u86 86),Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5175,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2626 116),Z6762,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3716,Z7745,(R Z162 u8 8)⟩,⟨Z1148,(R Z4500 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1935 101),(R Z5670 u100 100),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2832,Z6906,Z2832,Z2832⟩⟩,⟨⟨Z469,(R Z3976 u8 8),Z469,Z469⟩,⟨(R u27 Z1365 27),Z4652,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2163,Z6065,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7059,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z665,(R Z4132 u86 86),Z665,Z665⟩,⟨Z1507,(R Z4847 u8 8),Z1507,Z1507⟩,⟨Z2395,(R (R Z6337 u16 16) u80 80),Z2395,Z2395⟩,⟨Z3273,(R Z7236 u24 24),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3540,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),(R Z4366 u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1759 u100 100),(R Z5342 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 Z2703 37),(R (R Z6791 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3757,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z4532,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1985 101),(R (R Z5770 u100 100) u120 120),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2917 57),(R (R Z6941 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z508,(R (R Z4012 u8 8) u100 100),Z508,Z508⟩,⟨(R u91 Z1388 91),Z4686,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),(R (R Z6173 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3124 57),(R Z7109 u24 24),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z702,Z4168,Z702,Z702⟩,⟨Z1529,(R (R Z4899 u8 8) u120 120),Z1529,Z1529⟩,⟨Z2433,Z6370,Z2433,Z2433⟩,⟨Z3319,(R (R Z7296 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,Z7529,(R u1 Z43 1)⟩,⟨Z1021,Z4412,Z1021,Z1021⟩,⟨(R Z1815 u100 100),(R Z5461 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2754,Z6830,Z2754,Z2754⟩⟩,⟨⟨Z348,Z3816,Z348,Z348⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4568 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5851,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2941 121),Z6982,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4042 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z4722,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6236 u16 16) u80 80),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u46 Z3174 46),(R Z7151 u128 128),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z746 u16 16),Z4224,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1554 27),(R Z5073 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,Z6582,Z2541,Z2541⟩,⟨Z3373,Z7367,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7665 u24 24),(R u1 Z90 1)⟩,⟨(R u21 Z1057 21),Z4450,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1890 101),(R Z5550 u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6875,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z402,Z3841,Z402,Z402⟩,⟨Z1344,Z4610,Z1344,Z1344⟩,⟨(R u121 Z2093 121),Z6000,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),Z7029,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4086,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1476,(R Z4787 u8 8),Z1476,Z1476⟩,⟨(R u46 Z2341 46),(R (R Z6308 u16 16) u80 80),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3251,(R (R Z7193 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4276 u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1598 91),Z5125,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2581 116),Z6723,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3420,(R (R (R Z7423 u16 16) u24 24) u80 80),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3508,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z15 1)⟩,⟨(R Z932 u86 86),(R (R Z4332 u86 86) u100 100),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5190,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z6770,Z2646,Z2646⟩⟩,⟨⟨(R Z167 u8 8),Z3722,Z7771,(R Z167 u8 8)⟩,⟨(R u21 Z1163 21),Z4508,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1957 u110 110),(R Z5734 u120 120),(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨Z2852,(R Z6916 u128 128),Z2852,Z2852⟩⟩,⟨⟨Z478,(R Z3984 u8 8),Z478,Z478⟩,⟨(R u27 Z1369 27),(R Z4660 u120 120),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2193 u44 44),Z6090,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7071 u16 16) u80 80),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z670,Z4140,Z670,Z670⟩,⟨Z1512,(R Z4858 u8 8),Z1512,Z1512⟩,⟨Z2406,(R (R Z6341 u16 16) u80 80),Z2406,Z2406⟩,⟨Z3277,Z7254,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R Z7503 u24 24),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),(R Z4382 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1763,Z5402,Z1763,Z1763⟩,⟨(R u37 Z2712 37),Z6798,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z294 u86 86),Z3780,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1200 u85 85),(R Z4540 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),(R Z5782 u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2927 57),(R Z6947 u24 24),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z512,(R Z4020 u8 8),Z512,Z512⟩,⟨(R u91 Z1392 91),(R Z4694 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),Z6177,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3138 121),(R Z7116 u24 24),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4178,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1536,(R Z4911 u100 100),Z1536,Z1536⟩,⟨(R u46 Z2438 46),(R Z6464 u24 24),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3325,(R (R Z7302 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7543,(R u65 Z63 65)⟩,⟨Z1027,Z4424,Z1027,Z1027⟩,⟨Z1825,(R (R Z5471 u86 86) u100 100),Z1825,Z1825⟩,⟨Z2766,Z6843,Z2766,Z2766⟩⟩,⟨⟨Z380,Z3822,Z380,Z380⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4578 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2058 u100 100) u120 120),Z5872,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,⟨(R u121 Z2945 121),Z6993,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,⟨(R u91 Z1425 91),Z4730,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),Z6285,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,Z7170,Z3193,Z3193⟩⟩,⟨⟨Z764,Z4242,Z764,Z764⟩,⟨(R u27 Z1565 27),(R Z5090 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2559,Z6612,Z2559,Z2559⟩,⟨Z3380,Z7389,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3663,(R (R Z7687 u24 24) u128 128),(R u65 Z115 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4460,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1894 101),Z5596,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R Z6882 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨Z1348,Z4618,Z1348,Z1348⟩,⟨Z2117,(R (R Z6041 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2977 121),(R Z7036 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z628,Z4098,Z628,Z628⟩,⟨(R Z1494 u85 85),(R (R (R Z4803 u8 8) u86 86) u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z6312 u16 16) u80 80),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R Z3259 u128 128),(R (R Z7200 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z878 u85 85),Z4286,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1628 u24 24),Z5137,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2586,(R Z6730 u128 128),Z2586,Z2586⟩,⟨Z3437,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R (R Z7459 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z936,(R Z4346 u86 86),Z936,Z936⟩,⟨Z1726,(R (R Z5212 u86 86) u100 100),Z1726,Z1726⟩,⟨(R u116 Z2688 116),(R (R Z6779 u16 16) u80 80),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z190 u100 100),Z3745,Z7788,(R Z190 u100 100)⟩,⟨(R Z1173 u24 24),(R Z4516 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u37 Z1961 37),(R Z5747 u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2856 u120 120),Z6929,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z485,(R (R Z3991 u8 8) u86 86),Z485,Z485⟩,⟨(R u91 Z1379 91),Z4668,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2198 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7077 u16 16) u80 80),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u46 Z678 46),Z4148,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1517,(R (R Z4866 u8 8) u100 100),Z1517,Z1517⟩,⟨Z2415,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2415,Z2415⟩,⟨Z3281,Z7267,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z35,Z3579,Z7512,Z35⟩,⟨Z1003,Z4394,Z1003,Z1003⟩,⟨Z1774,(R (R Z5439 u86 86) u120 120),Z1774,Z1774⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6819 u24 24),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z298 u86 86),Z3787,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1244,Z4548,Z1244,Z1244⟩,⟨(R u101 Z1999 101),(R Z5786 u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),Z6951,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4028 u8 8),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1396 27),Z4706,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6203,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z3149 121),(R Z7136 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4186,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1545,(R Z4981 u100 100),Z1545,Z1545⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z6500,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,⟨Z3335,Z7309,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7644 u24 24),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),(R Z4432 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5492 u86 86),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2776 u38 38),Z6851,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z386,Z3828,Z386,Z386⟩,⟨Z1307,(R Z4588 u100 100),Z1307,Z1307⟩,⟨(R (R Z2062 u100 100) u120 120),Z5962,(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,⟨(R u57 Z2949 57),(R Z7000 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4064 u86 86),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1429 91),(R Z4755 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R (R Z6296 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7178,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z770,(R Z4256 u86 86),Z770,Z770⟩,⟨(R u91 Z1584 91),(R Z5095 u86 86),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2568 116),Z6713,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3386,(R (R Z7400 u16 16) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R Z7696 u128 128),(R u65 Z125 65)⟩,⟨(R u21 Z1102 21),Z4470,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1898 101),(R Z5615 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,Z6891,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z4626,Z1352,Z1352⟩,⟨(R u46 Z2135 46),Z6045,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 Z2981 121),Z7043,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z637,Z4110,Z637,Z637⟩,⟨(R Z1499 u85 85),(R (R Z4810 u8 8) u86 86),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6316 u16 16) u80 80),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨Z3265,Z7205,Z3265,Z3265⟩⟩,⟨⟨Z896,(R Z4300 u120 120),Z896,Z896⟩,⟨Z1643,(R Z5144 u120 120),Z1643,Z1643⟩,⟨Z2610,Z6737,Z2610,Z2610⟩,⟨Z3445,(R (R Z7434 u16 16) u80 80),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R (R Z7466 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),(R Z4358 u86 86),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),(R Z5276 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z6784 u16 16) u80 80),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3750,Z7810,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z4524,Z1183,Z1183⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2862,(R (R Z6935 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨Z504,(R Z4004 u8 8),Z504,Z504⟩,⟨(R u91 Z1383 91),(R Z4678 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z6125,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R Z7083 u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z688,Z4158,Z688,Z688⟩,⟨Z1524,(R Z4888 u8 8),Z1524,Z1524⟩,⟨Z2429,Z6359,Z2429,Z2429⟩,⟨Z3285,Z7284,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3598,Z7522,(R u1 Z39 1)⟩,⟨(R (R Z1014 u24 24) u52 52),Z4402,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1791,(R Z5447 u86 86),Z1791,Z1791⟩,⟨(R u101 Z2738 101),(R Z6826 u24 24),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3810,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z4556 u100 100),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2017,(R Z5847 u120 120),Z2017,Z2017⟩,⟨(R u121 Z2936 121),(R Z6958 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4035 u8 8) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),(R Z4714 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z6230 u128 128),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3160,Z7143,Z3160,Z3160⟩⟩,⟨⟨Z738,(R Z4195 u86 86),Z738,Z738⟩,⟨(R Z1550 u86 86),Z5041,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2523 121),Z6562,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3352,Z7357,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z7655 u24 24),(R u65 Z71 65)⟩,⟨(R u116 Z1035 116),Z4442,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1883 37),(R Z5508 u86 86),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z6858,Z2784,Z2784⟩⟩,⟨⟨Z395,Z3835,Z395,Z395⟩,⟨Z1328,Z4600,Z1328,Z1328⟩,⟨(R u57 Z2070 57),(R Z5982 u24 24),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2954 57),(R Z7008 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4078,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1455 21),(R Z4766 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u46 Z2333 46),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u46 Z2333 46),(R u46 Z2333 46)⟩,⟨Z3211,(R (R Z7188 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z774 u80 80),Z4266,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1591 91),(R Z5100 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z6717,Z2577,Z2577⟩,⟨Z3407,(R (R Z7406 u16 16) u80 80),Z3407,Z3407⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3692,Z7736,(R u65 Z130 65)⟩,⟨Z1112,Z4486,Z1112,Z1112⟩,⟨(R u101 Z1903 101),Z5640,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2827,Z6899,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z4644,Z1356,Z1356⟩,⟨Z2152,(R Z6055 u24 24),Z2152,Z2152⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7050,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4120,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1503,(R (R Z4828 u8 8) u100 100),Z1503,Z1503⟩,⟨Z2386,(R (R Z6320 u16 16) u80 80),Z2386,Z2386⟩,⟨Z3269,Z7213,Z3269,Z3269⟩⟩,⟨⟨Z906,Z4308,Z906,Z906⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5154 u100 100),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2619 u52 52),(R (R Z6749 u16 16) u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3460,(R (R Z7441 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43124 ok43124)
