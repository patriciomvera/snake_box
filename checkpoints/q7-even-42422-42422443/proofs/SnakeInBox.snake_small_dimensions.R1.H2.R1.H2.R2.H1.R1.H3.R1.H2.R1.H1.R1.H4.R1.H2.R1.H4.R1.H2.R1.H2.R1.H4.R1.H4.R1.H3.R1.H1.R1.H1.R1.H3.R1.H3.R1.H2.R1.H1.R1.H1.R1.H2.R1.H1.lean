import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 122056126218266) (lf 57349)) (node (lf 88255274414894044026257412) (lf 98967589650476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 9297996777246626889772) (lf 12953575611) (lf 12953575611)) (node (lf 136905372803303) (lf 1062947929356861476) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 900803497552822404) (lf 15033172035) (lf 11006754852) (lf 900803497552822404)) (node (lf 15772115119) (lf 136354475212896) (lf 15772115119) (lf 15772115119)) (node (lf 1925315) (lf 9371810779537410097204) (lf 1925315) (lf 1925315)) (node (lf 2007219) (lf 135805524623468) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278472) (lf 109964250480692) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030849705) (lf 9371954879332323426328) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248956256280) (lf 8265105231896812109908) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926889492541) (lf 6051171644292049518604) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52229017165839) (lf 131956831969382) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751533025091634) (lf 9371720700947792756776) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1144037465621479582) (lf 990890333439754248) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178773) (lf 8560289126291302236172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3211625) (lf 999883787054333978) (lf 1335431)) (node (lf 8412526037914533249156) (lf 116559910174766) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 8486511174787770613804) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9150634525732254580904) (lf 1044938479656304700) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112161729912964) (lf 1135014318682636312) (lf 8117459201921619902512) (lf 112161729912964)) (node (lf 59927477723149) (lf 139654889193596) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174915785) (lf 1144024268998164538) (lf 16174915785) (lf 16174915785)) (node (lf 8389566565) (lf 8117206978352254140424) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073885339) (lf 109964250579008) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466515) (lf 6641602571436743295004) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 693631315811188748) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122608365592719) (lf 95667712540696) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860085) (lf 8412553059507934543912) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 9395658764) (lf 15101321377) (lf 15101321377)) (node (lf 3326241) (lf 8560009904213916385294) (lf 3326241) (lf 3326241)))) (node (node (node (lf 90169349832837) (lf 3391859) (lf 103364830920736) (lf 90169349832837)) (node (lf 57727649128485) (lf 136351925076026) (lf 57727649128485) (lf 57727649128485)) (node (lf 680003) (lf 7084360467899201519662) (lf 680003) (lf 680003)) (node (lf 1639378441399468076) (lf 15570231400) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 221203) (lf 1116999920575774750) (lf 127556637229126) (lf 221203)) (node (lf 130304007577741) (lf 8412471985918548705304) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 9371954901322555981888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974951) (lf 6493992579054663139336) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 138551887888451) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515671) (lf 7896161312436369653788) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 1135039062526099552) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808577) (lf 7305649320498383061004) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 87046201075363972919820312) (lf 98966515908636) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557187741) (lf 8265096200508301541416) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307497681061) (lf 9529876494) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391797) (lf 9530507278) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 1044923083070963744) (lf 13355901063)) (node (lf 101716705222793) (lf 16913072252) (lf 101716705222793) (lf 101716705222793)) (node (lf 15638012103) (lf 8486529190285791756334) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 999920075568562268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 878307491996762156) (lf 15838593132) (lf 10268893331)) (node (lf 11745419407) (lf 1008916277895102488) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 1144030867007455316) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 122054918258696) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 9372062967922403770396) (lf 4362543129) (lf 4362543129)) (node (lf 69825364451359) (lf 1144050660901109880) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227913) (lf 8560136003903971360780) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453079196) (lf 138549069316126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905971869) (lf 9371981909726180720680) (lf 139100905971869) (lf 139100905971869)) (node (lf 1108013067185963174) (lf 10738393120) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3547567) (lf 90170288537626) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 10335813658) (lf 155655)) (node (lf 125905424130211) (lf 117659287601196) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 9298023798844391161900) (lf 12819325103) (lf 12819325103)) (node (lf 128108608430249) (lf 12013928496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812294652502148) (lf 1966275) (lf 990882086565675044) (lf 900812294652502148)) (node (lf 128655344107682) (lf 16107995236) (lf 128655344107682) (lf 128655344107682)) (node (lf 1941709) (lf 8412670159695316156468) (lf 1941709) (lf 1941709)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 828750302635278472) (lf 1026927929504596020) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607917) (lf 1144046256949018648) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087579) (lf 9371909876321398472788) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 8117206980551277395980) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521357615247) (lf 138554572243011) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845873339) (lf 9150368779262130241576) (lf 16845873339) (lf 16845873339)) (node (lf 6510338141) (lf 1044933528968298504) (lf 6510338141) (lf 6510338141)) (node (lf 3293461) (lf 1044912086746726412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3195245) (lf 1044919784536080410) (lf 1597603)) (node (lf 6912548903) (lf 136351119769646) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 8486529189186280128556) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976939) (lf 13288529990) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 878300893853155356) (lf 8707854091473201627184) (lf 9961448981879698046982)) (node (lf 15906250925) (lf 7084252369413516525592) (lf 15906250925) (lf 15906250925)) (node (lf 15034056904) (lf 963880284305670208) (lf 15034056904) (lf 15034056904)) (node (lf 16712114405) (lf 84671522357256) (lf 16712114405) (lf 16712114405))) (node (node (lf 981886983952629915) (lf 1026927930309902400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447589) (lf 1080958479038251036) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718556701) (lf 9371954913417183887446) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023726687) (lf 6936696424625011425292) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140627843104910) (lf 13423018008) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977645) (lf 8265006128515753967656) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778806307) (lf 891811141905858572) (lf 6778806307) (lf 6778806307)) (node (lf 3260709) (lf 738668412804562958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 120957017227296) (lf 2617319431)) (node (lf 89464347790445215167578120) (lf 123158187999296) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1859779) (lf 9150422825756193669166) (lf 1859779) (lf 1859779)) (node (lf 139104396091621) (lf 1466478) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 945853788618670227) (lf 878307491728326696) (lf 122060555403356) (lf 945853788618670227)) (node (lf 130304812884109) (lf 1080958478769815576) (lf 130304812884109) (lf 130304812884109)) (node (lf 761941) (lf 1117024661869101120) (lf 761941) (lf 761941)) (node (lf 2023639) (lf 8191093033839028895752) (lf 2023639) (lf 2023639))) (node (node (lf 6241394717) (lf 1008922877850550356) (lf 6241394717) (lf 6241394717)) (node (lf 1466519) (lf 8265105201110486532124) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 9372081019704308629600) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889394241) (lf 738667312084975628) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88521357631641) (lf 117658213859356) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021045) (lf 8412679160297501147176) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079461) (lf 98415821193230) (lf 134706081079461) (lf 134706081079461)) (node (lf 3473719) (lf 8707854072781503954958) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188963496369373188) (lf 3309953) (lf 96768029491236) (lf 1188963496369373188)) (node (lf 6789194545579406164104) (lf 125358553464916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127556839325832) (lf 9298194936729743179822) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503584176538181550126) (lf 1062970470351863900) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10671546515) (lf 1035935128222482476) (lf 8560280150977884684358) (lf 10671546515)) (node (lf 26941189365801) (lf 7896161310237346398232) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885333) (lf 1117010368754810966) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 9127854088) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 1035951072684589152) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526453) (lf 8264916051025648255006) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 1112466082901360648) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178765) (lf 127552744914956) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 900815594528817196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1908841) (lf 1044933530578911264) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 96767358402586) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 891797395997245466) (lf 548883)) (node (lf 125905692598437) (lf 16107536428) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 7896161321232462676012) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899593) (lf 98418102747184) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 878300893584719896) (lf 8707709976285125509168) (lf 1155085)) (node (lf 26941055082509) (lf 136354877866086) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 9150611980239078457396) (lf 15906480269) (lf 15906480269)) (node (lf 1859795) (lf 76974940848136) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 1144021519816441908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1080969475564880044) (lf 6862945485923151052828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846135515) (lf 9150593983432754987092) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 5903651734897633214476) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606352326807) (lf 1135043458626453624) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150620029082) (lf 7896017203845363302440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338081) (lf 98415418392584) (lf 6510338081) (lf 6510338081)) (node (lf 3244315) (lf 6936669404126758780942) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73733) (lf 3162479) (lf 8117306070738196004896) (lf 73733)) (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 9150620983040286703660) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925347) (lf 14764925020) (lf 1925347) (lf 1925347))) (node (node (lf 81605370723245044522893318) (lf 131954482839580) (lf 120958896275516) (lf 81605370723245044522893318)) (node (lf 12684992653) (lf 9371648634557661675544) (lf 12684992653) (lf 12684992653)) (node (lf 5839167571) (lf 8265096213702441074752) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 693629116787933192) (lf 16980549845) (lf 16980549845))) (node (node (lf 2214830107) (lf 1135014321366990912) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675520925874) (lf 7084387479601361141788) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492372788973043740) (lf 1144046261109768278) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140204511772894) (lf 8191075021639542636556) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 35736342749213) (lf 126454038577176) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311917) (lf 9298023796645367906344) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 1044933529236733964) (lf 15504007331) (lf 15504007331)) (node (lf 3457321) (lf 8560136005003482988558) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3539321) (lf 10738319392) (lf 4764852231)) (node (lf 97318121824393) (lf 138551351017536) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 990900781685899334) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687645) (lf 1008913530189774888) (lf 14764998748) (lf 5704687645)) (node (lf 61026184060943) (lf 8412526029114077249560) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 9372062987713613070400) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121032761) (lf 8117360100739585015816) (lf 8121032761) (lf 8121032761))) (node (node (lf 4093878285) (lf 1117009268907638868) (lf 4093878285) (lf 4093878285)) (node (lf 1368215) (lf 9371954881531346681884) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 9298276031209849946212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 14167680481138641207360) (lf 7305703363693911605260) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 123705863954585) (lf 138548935098396) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138605) (lf 9371954888128416448552) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099005867797004452) (lf 1112510064575086618) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277117) (lf 1062927584767868942) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92919001325703) (lf 13087604776) (lf 103365099356196) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745539) (lf 8264979113515059462196) (lf 745539) (lf 745539)) (node (lf 16175177905) (lf 135804451029084) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642887) (lf 1144021519279570988) (lf 108860241985606) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 9298113859841822457880) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120885273) (lf 131956697792612) (lf 8120885273) (lf 8120885273)) (node (lf 17114816731) (lf 8560280116893024223240) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282853224602) (lf 1135030264486920288) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953526441) (lf 9150620975343705309214) (lf 12953526441) (lf 12953526441)) (node (lf 123710025195679) (lf 806234502379896840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293453) (lf 8117459182130410602508) (lf 3293453) (lf 3293453))) (node (node (lf 1859747) (lf 117659019165736) (lf 1859747) (lf 1859747)) (node (lf 1564735) (lf 6862999537914772619308) (lf 1564735) (lf 1564735)) (node (lf 66527500738601) (lf 806241101328810020) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195211) (lf 792718205402873882) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 990876587799576602) (lf 1204357)) (node (lf 125906229436549) (lf 98967723868206) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738221944865) (lf 8265105209906579554348) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789159081) (lf 16577429564) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652997285959254020) (lf 1008913529116033048) (lf 127555160834096) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 16913399932) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 9150449853951027707962) (lf 7449862223) (lf 7449862223)) (node (lf 8389599349) (lf 8707493781512778776584) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957989897410068490) (lf 131954483085370) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483379) (lf 8486258964412544385052) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 9298185950421209350228) (lf 14967070875) (lf 14967070875)) (node (lf 139104127525053) (lf 7305604284502109274124) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 85772107743256) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 9150395800859894513704) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 806232303625043980) (lf 70925010313249) (lf 70925010313249)) (node (lf 3178785) (lf 8559982882616152113166) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3309935) (lf 8117360113933724549152) (lf 303109)) (node (lf 15503515783) (lf 105565599039546) (lf 15503515783) (lf 15503515783)) (node (lf 869299194036617376) (lf 9298276000423524368428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1639378441399517284) (lf 14899142750) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11678236815) (lf 878300893987373086) (lf 12617367612) (lf 11678236815)) (node (lf 97318390243469) (lf 9297870665461944008728) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 8412724209487914467392) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 87970057289736) (lf 16443416757) (lf 16443416757))) (node (node (lf 1946378253) (lf 123158725681248) (lf 1946378253) (lf 1946378253)) (node (lf 93696104730989123072213014) (lf 963880281889751068) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890977949) (lf 9150621011627589025888) (lf 123709890977949) (lf 123709890977949)) (node (lf 70927023841401) (lf 720652914783420428) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53328528777241) (lf 139648178307096) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810909) (lf 1035937876733116456) (lf 68723570810909) (lf 68723570810909)) (node (lf 64328745951333) (lf 98415686975500) (lf 64328745951333) (lf 64328745951333)) (node (lf 3244337) (lf 122055320911886) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 8560280130087163756576) (lf 13355786375)) (node (lf 128104984289445) (lf 15302459492) (lf 128104984289445) (lf 128104984289445)) (node (lf 963880284776317062) (lf 1035937877135769646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8855504637150434525356) (lf 108863664537670) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182981059645284696068) (lf 1135014319756378152) (lf 14899216478) (lf 10182981059645284696068)) (node (lf 12819243183) (lf 7822284261949826400280) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 1026937276695609428) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708437688) (lf 8560136001704948105224) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88521223397517) (lf 1008923977362178134) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 9150620974244193681436) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701915) (lf 1144046262183510118) (lf 69825498701915) (lf 69825498701915)) (node (lf 3416479) (lf 8707655913298387664908) (lf 3416479) (lf 3416479))) (node (node (lf 123708011454621) (lf 117658348077086) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472877) (lf 9371972902526925963304) (lf 139101174472877) (lf 139101174472877)) (node (lf 61029942616135) (lf 1112479278651703328) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 8117288053041151606810) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 13087801408) (lf 120957285662756) (lf 110511187370117)) (node (lf 15772016813) (lf 136353804124246) (lf 15772016813) (lf 15772016813)) (node (lf 1679555) (lf 8265006135112823734324) (lf 1679555) (lf 1679555)) (node (lf 2023669) (lf 135804585246814) (lf 2023669) (lf 2023669))) (node (node (lf 204809) (lf 1135014320159031342) (lf 120954869891164) (lf 204809)) (node (lf 1369129474381414440) (lf 1080981568514342936) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120967193) (lf 136355549610104) (lf 8120967193) (lf 8120967193)) (node (lf 2072701) (lf 999873892657643528) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 131956697751652) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 8264916056523206393896) (lf 16711622825) (lf 16711622825)) (node (lf 122610245099679) (lf 12013600776) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244303) (lf 891789700623810572) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 16107503656) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 9150395803058917769260) (lf 8523341883) (lf 8523341883)) (node (lf 1621361843598295080) (lf 11006828580) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3342667) (lf 8560136011600552755226) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 127553684439066) (lf 155653)) (node (lf 88255274414894044227608580) (lf 105564659515436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 8412580083304722071596) (lf 12953575599) (lf 12953575599)) (node (lf 132506789404873) (lf 98417297440804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812293645844612) (lf 15033983072) (lf 11006902308) (lf 900812293645844612)) (node (lf 102266259734690) (lf 138553498501216) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 954873084245606452) (lf 1925339) (lf 1925339)) (node (lf 2056439) (lf 129754385612908) (lf 2056439) (lf 2056439))) (node (node (lf 87971199107208) (lf 954870335466537012) (lf 87971199107208) (lf 87971199107208)) (node (lf 132504104607919) (lf 1080989265095852056) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 8412679184486756958292) (lf 1794139) (lf 1794139)) (node (lf 70926889361469) (lf 6493893502061884063756) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882915343) (lf 1117019164512288870) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665754) (lf 6641611585233067819048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621446814) (lf 999873890375589896) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195157) (lf 8707863078881247084556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3309929) (lf 999883788262293530) (lf 1597575)) (node (lf 8412526040113556504708) (lf 123156980039726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 1080987067414741036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9150666052579047833768) (lf 103366106398780) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112161730035853) (lf 1144021517937393688) (lf 8560181059691454447664) (lf 112161730035853)) (node (lf 11879686309) (lf 5829873772398985314328) (lf 11879686309) (lf 11879686309)) (node (lf 16175079629) (lf 9298167921729048674362) (lf 16175079629) (lf 16175079629)) (node (lf 8389566517) (lf 8190993954647226564616) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073901723) (lf 954870336271843392) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 6862963500321660567580) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 8486511197877514797142) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 693631317019148300) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7010483411371519295630) (lf 98966247473176) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 9150422822457658785832) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101304993) (lf 12013633548) (lf 15101304993) (lf 15101304993)) (node (lf 3178789) (lf 6493992582353198022670) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3424627) (lf 8117414157129253093408) (lf 1105927)) (node (lf 57727112224777) (lf 138550948364346) (lf 57727112224777) (lf 57727112224777)) (node (lf 811075) (lf 9150395804158429397038) (lf 811075) (lf 811075)) (node (lf 132507057873125) (lf 16577790056) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1812127763) (lf 1135014319085289502) (lf 129755660517446) (lf 1812127763)) (node (lf 103915460010125) (lf 9371702677753190219800) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 9298185939426093072448) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 6936714436824497684488) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 138551888470140) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023609) (lf 8265096193911231774748) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 1144046261780856928) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023611969) (lf 8117306059743079727116) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10625756967207516225564) (lf 105563585773596) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472891) (lf 8412670153098246389800) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081112293) (lf 12013649934) (lf 134706081112293) (lf 134706081112293)) (node (lf 3473717) (lf 8117459183229922230286) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 1062937481580478496) (lf 7305658333200028598407)) (node (lf 128105521225897) (lf 17047289982) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512009) (lf 9150611976940543574062) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538450182222) (lf 1044956071842349148) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671562903) (lf 109964250415148) (lf 15838740588) (lf 10671562903)) (node (lf 12819226767) (lf 131954818351128) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568553853078) (lf 1008923977697722454) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 127552476479496) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 1144031961552699403) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120705081) (lf 9372080982320913285148) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1144052859924365436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 108861046964236) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880453079192) (lf 139648580960286) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100905906333) (lf 1117024660258488360) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076843046387410583718) (lf 16577200160) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 8117306067439661121562) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3293533) (lf 8191246166121964421146) (lf 286727)) (node (lf 125906229436579) (lf 123156845821996) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 9371810775139363586092) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803301) (lf 11812134960) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 106507) (lf 16644595832) (lf 999889285820432420) (lf 106507)) (node (lf 128655344124066) (lf 136354743648356) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679501) (lf 8412724202890844700724) (lf 1679501) (lf 1679501)) (node (lf 2056419) (lf 5903588682303826657288) (lf 2056419) (lf 2056419))) (node (node (lf 101165808427144) (lf 131954483036212) (lf 101165808427144) (lf 101165808427144)) (node (lf 132504104607913) (lf 9372080980121890029592) (lf 132504104607913) (lf 132504104607913)) (node (lf 8255135771) (lf 8412724220483030745172) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792889672658288700) (lf 8190993956846249820172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014166282395) (lf 138554572824700) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001394393243) (lf 9297942731852075089960) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010329693) (lf 1044909888327450632) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326229) (lf 1044912087954685964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 873787397950718084) (lf 3260781) (lf 84670986174490) (lf 873787397950718084)) (node (lf 11342766243) (lf 139649654702126) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906726115) (lf 16577511494) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 878307490923020316) (lf 8560289146082511536176) (lf 9961593097067773902854)) (node (lf 12684992677) (lf 900805697581842456) (lf 12684992677) (lf 12684992677)) (node (lf 16107798728) (lf 1008916280579457088) (lf 16107798728) (lf 16107798728)) (node (lf 16712114389) (lf 8191047997842755108872) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983818403986) (lf 1035935129564659776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702591025317) (lf 6862999529118679597084) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441861204) (lf 9150621006130030886998) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 69827243663455) (lf 87970325725196) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8191210140627843072142) (lf 116558433779736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977629) (lf 8412580081105698816040) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1112510063635562508) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 96766553096206) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 122056528871456) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 126456722931776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 2023534) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007385) (lf 109964250382376) (lf 127558113624156) (lf 3557007385)) (node (lf 8707709976289488437388) (lf 9150359763266782461976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134155184283858) (lf 1135039060378615872) (lf 134155184283858) (lf 134155184283858)) (node (lf 2039929) (lf 8707601867903835865096) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 1026937276360065108) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 1080981568782778396) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 1080990369707769956) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926620958785) (lf 738667313292935180) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 106113677910173) (lf 123155772080156) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399599773) (lf 8412724196293774934056) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611234) (lf 806234503587856410) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3359035) (lf 990869990729809934) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292462395396) (lf 3342721) (lf 8117360116132747804708) (lf 1188972292462395396)) (node (lf 8560118009301034123428) (lf 16107864148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745551) (lf 9298276001523035996206) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 1062970466325332060) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642899) (lf 131954482970668) (lf 990900778263347270) (lf 14429642899)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167513) (lf 1144031966519083094) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 8117459179931387346952) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 131956429316192) (lf 121508719730829) (lf 121508719730829)) (node (lf 12416622761) (lf 9371720695450234617886) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 806229004821676040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195149) (lf 129751768203276) (lf 3195149) (lf 3195149))) (node (node (lf 1351843) (lf 105564391079976) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 7895990184446622285868) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500755045) (lf 1062947929088426016) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 7305703371390492999706) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 891797397205205018) (lf 548899)) (node (lf 125906229469349) (lf 136350985551916) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899561) (lf 12616958003) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206980094170578948) (lf 878307490654584856) (lf 108863462883376) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 138553901154406) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 9298185932829023305780) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7305541231908302716936) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 878307492936286266) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1080969475564880040) (lf 7084306414808068325404) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832853147) (lf 9298167936022699835476) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527069) (lf 6051225687487578062860) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 1144050653250650179) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 8264952085320225423400) (lf 1548349) (lf 1548349)) (node (lf 70925010329633) (lf 98415418540040) (lf 70925010329633) (lf 70925010329633)) (node (lf 3277083) (lf 84671925010446) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 8191093047033168429088) (lf 2483101701)) (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 9371981911925203976236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056427) (lf 16577691740) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911367) (lf 1116999920441557020) (lf 122058407919676) (lf 96217938911367)) (node (lf 15906349229) (lf 6198817661073102192664) (lf 15906349229) (lf 15906349229)) (node (lf 6107619411) (lf 1080980471687053376) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 693629117995892744) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236557) (lf 1144021520621748288) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098979476296319140) (lf 1080969474154692636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441811996) (lf 9150612004428334268512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140204511772862) (lf 8560009903114404757516) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 53328528793629) (lf 16107372568) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311901) (lf 9371810772940340330536) (lf 68723839311901) (lf 68723839311901)) (node (lf 8634112179769926238370) (lf 1112516660705427468) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522857) (lf 846754802653691918) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 10738466848) (lf 9597689991)) (node (lf 128104447402121) (lf 139650862661696) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 954873083842953262) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 1112510067527876678) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182836931263069306884) (lf 1026927928699289640) (lf 127558247841886) (lf 10182836931263069306884)) (node (lf 61026049777679) (lf 9150395792063801491480) (lf 61026049777679) (lf 61026049777679)) (node (lf 16376365269) (lf 9372081002112122585152) (lf 16376365269) (lf 16376365269)) (node (lf 113643749955258445950943288) (lf 8560081958509419560968) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6241361933) (lf 1135023667417153620) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 8486529180390187106332) (lf 2023591) (lf 2023591)) (node (lf 9298154428528259072156) (lf 9372063007504822370404) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 8117360102938608271372) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454623) (lf 139648446742556) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557138589) (lf 8486529186987256873000) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008066820260004) (lf 1112511164086730778) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309885) (lf 1062927585975828494) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110511187370119) (lf 13087637548) (lf 8117414159328276348964) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 123159664394326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 876611) (lf 8412553066105004310580) (lf 876611) (lf 876611)) (node (lf 16175145137) (lf 1044957171353976926) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 878307492130979886) (lf 8560289170271767347292) (lf 1253401)) (node (lf 1369121227842879528) (lf 9371900836136794882072) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120967253) (lf 1117018065336205412) (lf 8120967253) (lf 8120967253)) (node (lf 17114816699) (lf 990866692194926600) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939724) (lf 1144037459110920203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526425) (lf 6641602578033813061672) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 738665113665699848) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 8191246158425383026700) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 7084360466799689891884) (lf 4362592315) (lf 4362592315)) (node (lf 1621361843598311524) (lf 846775147242684452) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244363) (lf 103364428267546) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 990876589007536154) (lf 1335429)) (node (lf 6641602578041397330052) (lf 102266258800686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 9150548925446248644652) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835670185) (lf 891816092325429308) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293049477) (lf 1026927927625547800) (lf 129754184122416) (lf 95118293049477)) (node (lf 33538124849165) (lf 17047617662) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 9298023806540972556346) (lf 6375989263) (lf 6375989263)) (node (lf 8121131109) (lf 630578723212591112) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421711769747) (lf 1116999922454822970) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482931) (lf 1080956280014962716) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 1117024663211278420) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703836) (lf 8117261023746805940236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 105014032031887) (lf 86871619387416) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 9297969753449839362088) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838113) (lf 806234502648332300) (lf 8657838113) (lf 8657838113)) (node (lf 3211553) (lf 8707556835206096961550) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 8191147090228696973344) (lf 9463472261)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (node (lf 869298094524989600) (lf 9372062976718496792620) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1639370194860933164) (lf 16577708126) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95668115988614) (lf 878307491057238046) (lf 12617515068) (lf 95668115988614)) (node (lf 130304007577765) (lf 6346436649659320827928) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 1080987068756918336) (lf 14698602707) (lf 14698602707)) (node (lf 9298276040562678857908) (lf 8117288043145546956808) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4093878299) (lf 125357748936804) (lf 4093878299) (lf 4093878299)) (node (lf 1515699) (lf 1008916278163537948) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 9298194964217533874272) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841377) (lf 6493992581253686394892) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53330676293661) (lf 86871887822876) (lf 53330676293661) (lf 53330676293661)) (node (lf 95509714830349899516968988) (lf 131954818482216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930430971941) (lf 1112477078420455438) (lf 59930430971941) (lf 59930430971941)) (node (lf 3309873) (lf 127552879132686) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 8707854082677108604960) (lf 10134610055)) (node (lf 101716168319113) (lf 15436677222) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 1117002670428586030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9298240007368015970476) (lf 135802974486598) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981059645553131524) (lf 1144021519011135528) (lf 129757942218856) (lf 10182981059645553131524)) (node (lf 11879702671) (lf 8265006119719660945432) (lf 11879702671) (lf 11879702671)) (node (lf 122609976533143) (lf 131955624050772) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 846751504118808584) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103914654638235) (lf 1026938375871692886) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 1117024659453181980) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 103363488743436) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454617) (lf 123155906297886) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 1080990365681238056) (lf 139101174472861) (lf 139101174472861)) (node (lf 108203214755541699262988326) (lf 846775146974248992) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408193) (lf 8560009910810986151962) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261111941) (lf 1638595) (lf 122056797306916) (lf 110512261111941)) (node (lf 15772115117) (lf 139652339056726) (lf 15772115117) (lf 15772115117)) (node (lf 1794253) (lf 8486367063997741006900) (lf 1794253) (lf 1794253)) (node (lf 2056437) (lf 1062977067421630568) (lf 2056437) (lf 2056437))) (node (node (lf 2214797321) (lf 1144021519413788718) (lf 122054381518942) (lf 2214797321)) (node (lf 97318524526761) (lf 9150548914451132366872) (lf 97318524526761) (lf 97318524526761)) (node (lf 1549304248956272724) (lf 138554572865660) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 70926889607277) (lf 8707908112678497615880) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 18144022454287) (lf 1117018065000661092) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622809) (lf 8412490009113151242280) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612319) (lf 9127780360) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260687) (lf 8560280119092047478796) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 136350717116456) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404901) (lf 16577232932) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178841) (lf 846761399723458586) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 129752707727386) (lf 286725)) (node (lf 95119098552483) (lf 13423181868) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 1080969475228434476) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404841) (lf 98417297588260) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454317793297612932) (lf 15302418532) (lf 8191345250811324891172) (lf 7379454317793297612932)) (node (lf 128654538801314) (lf 139653010145376) (lf 128654538801314) (lf 128654538801314)) (node (lf 128657491853506) (lf 7896161325630509187124) (lf 128657491853506) (lf 128657491853506)) (node (lf 2023651) (lf 12013535342) (lf 2023651) (lf 2023651))) (node (node (lf 101165808427158) (lf 963877534721294388) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751766697) (lf 1080990364607496216) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376104027) (lf 9150548947436481200212) (lf 6376104027) (lf 6376104027)) (node (lf 68727329366109) (lf 78074720927756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52231030431771) (lf 1135033563021803622) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819341499) (lf 7084333443002902364200) (lf 12819341499) (lf 12819341499)) (node (lf 1144036915530088606) (lf 999873892053663752) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227925) (lf 999876090472939532) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3342697) (lf 8707908122574102265882) (lf 1335443)) (node (lf 8412526040113757855876) (lf 126455514972206) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 9150593961442522431532) (lf 106115691421857) (lf 106115691421857)) (node (lf 9150666052578913616040) (lf 13288128563) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828892453707908) (lf 878294296783290396) (lf 8191345257408394657840) (lf 918828892453707908)) (node (lf 12685025453) (lf 6420169582758764707864) (lf 12685025453) (lf 12685025453)) (node (lf 16175079625) (lf 9298185936127558189114) (lf 16175079625) (lf 16175079625)) (node (lf 7852564533) (lf 6051225685288554807304) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402579759250) (lf 963877535526600768) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094074917) (lf 7084324429206577840156) (lf 4094074917) (lf 4094074917)) (node (lf 53332555767837) (lf 1080987070233313366) (lf 53332555767837) (lf 53332555767837)) (node (lf 1139544861982818492) (lf 6051252709085342334988) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8191075032088930599054) (lf 102264782405656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860077) (lf 9297996775047603634216) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709958095008) (lf 9396215820) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195173) (lf 90169483231246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3539315) (lf 8560136014899087638560) (lf 1006706695)) (node (lf 57727649128457) (lf 13423345728) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 9297969756748374245422) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 15839158380) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403111059) (lf 878296496611885096) (lf 13288456262) (lf 10403111059)) (node (lf 130304812884133) (lf 7822194189957278826520) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820755) (lf 9150620994035402981440) (lf 6241820755) (lf 6241820755)) (node (lf 2089207) (lf 90169080578056) (lf 2089207) (lf 2089207))) (node (node (lf 2214830093) (lf 139651400097918) (lf 2214830093) (lf 2214830093)) (node (lf 1564851) (lf 8412670146501176623132) (lf 1564851) (lf 1564851)) (node (lf 139103322218701) (lf 9298276029010826690656) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889590881) (lf 8191093036038052151308) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10625756967207516225560) (lf 13423050780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399665325) (lf 1080980470076440616) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 9530433550) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359031) (lf 8191345238716696985614) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3178881) (lf 87969521057824) (lf 1122313)) (node (lf 128104984289417) (lf 117661971955796) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 9371972905825460846638) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 1112516666074136668) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 1048686) (lf 10268893319)) (node (lf 855780697969049742) (lf 1117002668952191000) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798001593970114710) (lf 1026938376207237206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833403) (lf 129751499767816) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638221) (lf 1144031966183538774) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825541145) (lf 6420241643651337650206) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 9372081032898448162936) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3293449) (lf 120955675049996) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453062808) (lf 94569274638376) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7084401006900703232156) (lf 9298275998224501112872) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108013067185733798) (lf 1112497970349654048) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3211591) (lf 8191093043734633545754) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3342685) (lf 8560181047596826542106) (lf 548871)) (node (lf 99517413531813) (lf 125355869110316) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 954873083708735532) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388489) (lf 16577331248) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 122891) (lf 16913031292) (lf 1062939680603734052) (lf 122891)) (node (lf 1417261) (lf 139653278580836) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 8486511179185817124916) (lf 15906611405) (lf 15906611405)) (node (lf 2056403) (lf 6051162634893771505672) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1116999922052169780) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 6346436651858344083484) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967087323) (lf 8486511196778003169364) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180253) (lf 8559928838321111941132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606352326811) (lf 139654084452478) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 6862999535715749363752) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051105) (lf 1112516660436992008) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162395) (lf 1062926486464200716) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3309933) (lf 6936714450018637217824) (lf 1089541)) (node (lf 11745435815) (lf 102266661453876) (lf 11745435815) (lf 11745435815)) (node (lf 106115557105825) (lf 9298185928430976794668) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846266603) (lf 14764703795) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 954848888547205148) (lf 8707908134668730171440) (lf 9961593105863866925062)) (node (lf 11611185293) (lf 7822122132363240767512) (lf 11611185293) (lf 11611185293)) (node (lf 16107962572) (lf 1026930679088971840) (lf 16107962572) (lf 16107962572)) (node (lf 16712114357) (lf 8559982879317617229832) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952621714) (lf 131954483134528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 7084360458003596869660) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839366271999406669852) (lf 9298194958719975735382) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634747966) (lf 7305631306099873546252) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191210140077751713934) (lf 123155503644696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 8486367057400671240232) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 999897532962947084) (lf 15772459235) (lf 15772459235)) (node (lf 3326245) (lf 103363622961166) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 127554087092256) (lf 1543626759)) (node (lf 89464347826477860678565896) (lf 16107700288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027736550504854511682) (lf 8412580084404233699374) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091597) (lf 1466496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704491033) (lf 954870334661230632) (lf 129757136912476) (lf 5704491033)) (node (lf 1433647) (lf 1080959578281459736) (lf 1433647) (lf 1433647)) (node (lf 14765695186) (lf 1144046259633373248) (lf 14765695186) (lf 14765695186)) (node (lf 8121131113) (lf 738665114269679624) (lf 8121131113) (lf 8121131113))) (node (node (lf 51129505521677) (lf 131955623100483) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 9150593952646429409308) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 9150621013826612281444) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14167680482238421467232) (lf 6936768482219049484300) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 123705863954589) (lf 16107405340) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021037) (lf 9150593959243499175976) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 12013748250) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 990869991937769486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 8191147092427720228900) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876623) (lf 7084387492795500675124) (lf 876623) (lf 876623)) (node (lf 16175177961) (lf 1112518865097424988) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671546503) (lf 1116999921515298860) (lf 1044943973791891526) (lf 10671546503)) (node (lf 35737416622121) (lf 8412670144302153367576) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967255) (lf 1117015866312949856) (lf 8120967255) (lf 8120967255)) (node (lf 16980598971) (lf 8560181037701221892104) (lf 16980598971) (lf 16980598971))) (node (node (lf 846764701413228684) (lf 1117015865977405536) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 954873082769211422) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 1112473779482869768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 9396142092) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 13423149096) (lf 15235063971) (lf 15235063971)) (node (lf 9298010295745849426076) (lf 8264925065921484406828) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731273498665) (lf 1112518861070893088) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342663) (lf 8191147086930162090010) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 8560280126788628873242) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 138550008840236) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 8412670155297269645356) (lf 1581121) (lf 1581121)) (node (lf 136905372803273) (lf 12617932860) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1206988890263601156) (lf 109964250251288) (lf 120958090969136) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 139653412798566) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731143) (lf 9371972909123995729972) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 954870335869190202) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1080969475564863656) (lf 900812294920142876) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070931) (lf 1080989269122383956) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527037) (lf 6936669403027247153164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122606352326799) (lf 1144050657881211000) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026805) (lf 8412526037910170271784) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838173) (lf 806229005090111500) (lf 8657838173) (lf 8657838173)) (node (lf 3293467) (lf 8117261024846317568014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106501) (lf 3260783) (lf 738678308409212960) (lf 106501)) (node (lf 11745419399) (lf 16107601972) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118368) (lf 1135039059036438572) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 14898937907) (lf 1941613) (lf 1941613))) (node (node (lf 10604372102) (lf 1135014318951071772) (lf 127555966140476) (lf 10604372102)) (node (lf 15906218125) (lf 6346391613663047041048) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 8486466149786613104704) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 6051252706886319079432) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477275) (lf 116561655914580) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675319574692) (lf 9298023790048298139676) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890978005) (lf 9298185957018279116896) (lf 123709890978005) (lf 123709890978005)) (node (lf 1148555360443547838) (lf 8707583855704349605900) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 53330676293663) (lf 136349643374616) (lf 53330676293663) (lf 53330676293663)) (node (lf 33538661785629) (lf 954873083440300072) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 1062947927746248716) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 108861181181966) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 8117459193125526880288) (lf 10134560903)) (node (lf 101716705222821) (lf 14362935382) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023044231) (lf 1008916279371497518) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368016167116) (lf 1044943977214443590) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10182981046451145162756) (lf 131954482937896) (lf 129757271130206) (lf 10182981046451145162756)) (node (lf 61027123585039) (lf 7822257240352062128152) (lf 61027123585039) (lf 61027123585039)) (node (lf 1761367) (lf 963886881912307796) (lf 1761367) (lf 1761367)) (node (lf 136905708437736) (lf 8707655911099364409352) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6241624093) (lf 1144030866671910996) (lf 6241624093) (lf 6241624093)) (node (lf 2023575) (lf 1080989265364287516) (lf 2023575) (lf 2023575)) (node (lf 9298167940976408625308) (lf 9372081021903331885156) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227907) (lf 8191147079233580695564) (lf 3227907) (lf 3227907))) (node (node (lf 106113677893785) (lf 105563719991326) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472885) (lf 1080989266169593896) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099008067021611172) (lf 1062947928685772826) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326269) (lf 6936696432321592819738) (lf 3326269) (lf 3326269)))) (node (node (node (lf 110512261111943) (lf 13087653934) (lf 8707709969688055742500) (lf 110512261111943)) (node (lf 11745468579) (lf 126458199326806) (lf 11745468579) (lf 11745468579)) (node (lf 876635) (lf 9297996781644673400884) (lf 876635) (lf 876635)) (node (lf 132506990739632) (lf 1062971569863491678) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 2214797321) (lf 131954482987054) (lf 999920070938050652) (lf 2214797321)) (node (lf 1369129474381430828) (lf 8265105198911463276568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510256153) (lf 131956832010342) (lf 6510256153) (lf 6510256153)) (node (lf 16846119099) (lf 8560289124092278980616) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873420) (lf 1144037459110920259) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711688377) (lf 900814494748737576) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 846775145363636232) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 8707754992490189996044) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 900818893063749676) (lf 8523358271) (lf 8523358271)) (node (lf 1621353597059760168) (lf 11006271524) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260747) (lf 7305757414586021543962) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 8560289133987883630618) (lf 1597573)) (node (lf 8412526040113757855906) (lf 105564793733166) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862567457) (lf 9371909854331165917228) (lf 70922862567457) (lf 70922862567457)) (node (lf 9150666052579048063144) (lf 990895284127760444) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 94568470126724) (lf 131954482806808) (lf 11812061232) (lf 94568470126724)) (node (lf 59927477723173) (lf 138555109113976) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731087) (lf 9371810782835944980538) (lf 7449731087) (lf 7449731087)) (node (lf 8121131093) (lf 5682236760618164142088) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 1135014320964337722) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532083) (lf 9150341751067296202780) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 1135039061720793172) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054703804) (lf 8559982881516640485388) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122606218076303) (lf 92369177608216) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504365) (lf 9371756729744811786280) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321437) (lf 1112485874379390988) (lf 15101321437) (lf 15101321437)) (node (lf 3244321) (lf 87970459942926) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 8560081971703559094304) (lf 11074084997)) (node (lf 57727649128487) (lf 123157785346106) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 9372080991117006307372) (lf 1597507) (lf 1597507)) (node (lf 1639378441399517228) (lf 15570108467) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1204243) (lf 954870333990141982) (lf 120959567364166) (lf 1204243)) (node (lf 103915728511117) (lf 7822176175558769311768) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 9150593972437638709312) (lf 14430134419) (lf 14430134419)) (node (lf 991351) (lf 8560009900915381501960) (lf 991351) (lf 991351))) (node (node (lf 6241361947) (lf 16107765955) (lf 6241361947) (lf 6241361947)) (node (lf 1564857) (lf 1035937875927810076) (lf 1564857) (lf 1564857)) (node (lf 121510733455517) (lf 9371981940512506298464) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023841345) (lf 6936714439023520940044) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625612834976808796184) (lf 92369446043676) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187765) (lf 1117002670025932840) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604255219359170596) (lf 806234502782550030) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3326257) (lf 129751902421006) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 990879887542419488) (lf 11208351879)) (node (lf 128105521160357) (lf 1966280) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 8265096203806836424750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 108863664685126) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553180676) (lf 878297596391964716) (lf 15570157672) (lf 10182981059645553180676)) (node (lf 97318524477583) (lf 1080969473886257176) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553951430) (lf 1117009269243183188) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708339384) (lf 108860778528776) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 121506840682651) (lf 131955758227542) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 1144046257217454108) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001951) (lf 9372063008604333998182) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178761) (lf 7305757406889440149516) (lf 3178761) (lf 3178761))) (node (node (lf 864779649745649816) (lf 125354929586206) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103915996946589) (lf 9150620980841263448104) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608643271) (lf 10737836064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440961) (lf 6493992588950267789338) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261243017) (lf 14228676692) (lf 127554355527716) (lf 110512261243017)) (node (lf 12550791331) (lf 126458870415456) (lf 12550791331) (lf 12550791331)) (node (lf 1925325) (lf 9150449850652492824628) (lf 1925325) (lf 1925325)) (node (lf 2007267) (lf 127555362357352) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 878304193998700596) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 1080987066072563736) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549291054145634328) (lf 139654084493438) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727732019293) (lf 1062924287440945160) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165851) (lf 1135032463510175844) (lf 52229017165851) (lf 52229017165851)) (node (lf 9150449853405299277976) (lf 8486276985408123666472) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621479638) (lf 16577003528) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293455) (lf 8707854071681992327180) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608610) (lf 138549740404776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 128108608659657) (lf 891811143516471332) (lf 128108608659657) (lf 128108608659657)) (node (lf 3211609) (lf 108861986488346) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548869) (lf 3244381) (lf 10335666202) (lf 548869)) (node (lf 99517145063587) (lf 116559775957036) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 9150449846254446313516) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915945) (lf 11811577904) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 900812294652502150) (lf 15436636262) (lf 8707854084876131860516) (lf 900812294652502150)) (node (lf 128655344124076) (lf 126459138850916) (lf 128655344124076) (lf 128655344124076)) (node (lf 1810637) (lf 8265096207105371308084) (lf 1810637) (lf 1810637)) (node (lf 2023635) (lf 5239505895649074839560) (lf 2023635) (lf 2023635))) (node (node (lf 101165338640520) (lf 1008913530995081268) (lf 101165338640520) (lf 101165338640520)) (node (lf 132503030833321) (lf 1117024659184746520) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 9298122900026426048596) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 7305550241306580729868) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 136355549569144) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107355) (lf 8412499016312405999656) (lf 12685107355) (lf 12685107355)) (node (lf 1843297) (lf 1044909887320383496) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 999876091680899084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1044919783328120858) (lf 1597587)) (node (lf 3154452519) (lf 16107552814) (lf 3154452519) (lf 3154452519)) (node (lf 106115691323553) (lf 9371954890327439704108) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 13289021510) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 878296495806578716) (lf 8560280138883256778800) (lf 1171471)) (node (lf 11879686285) (lf 6641530511643681980440) (lf 11879686285) (lf 11879686285)) (node (lf 131956429390024) (lf 954873085050912832) (lf 131956429390024) (lf 131956429390024)) (node (lf 16980582645) (lf 6936669400828223897608) (lf 16980582645) (lf 16980582645))) (node (node (lf 981871590655615122) (lf 1008913531800387648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93091568025198314593337380) (lf 8412490002516081475612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 9150593984532266614870) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 6493974566855176880140) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 7822284270745919422504) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 16577036300) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 8117306060842591354894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 108862389141536) (lf 1543577607)) (node (lf 89464347826477860678582308) (lf 116561118134336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1728707) (lf 7084387489496965791790) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 16577822828) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161240211) (lf 878300894658461736) (lf 13288603718) (lf 14161240211)) (node (lf 130303739076749) (lf 7895981166252251250712) (lf 130303739076749) (lf 130303739076749)) (node (lf 7852499029) (lf 9371981922920320254016) (lf 7852499029) (lf 7852499029)) (node (lf 2023655) (lf 8117306057544056471560) (lf 2023655) (lf 2023655))) (node (node (lf 4093911069) (lf 963886881576763476) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 9150539909450900865052) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 9372063005305799114848) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889590849) (lf 8707601870102859120652) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10625756967207516209176) (lf 116558702215196) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399665309) (lf 9371900844932887904296) (lf 103916399665309) (lf 103916399665309)) (node (lf 134705812644005) (lf 16577052686) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408183) (lf 8560280120191559106574) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098481635332) (lf 3211649) (lf 6936768495413189017636) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 123159530176596) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 9150620984139798331438) (lf 15638012041) (lf 15638012041)) (node (lf 13503584176538449985582) (lf 1062970465587003443) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429659287) (lf 1026927928967725100) (lf 8191345269503022563398) (lf 14429659287)) (node (lf 1450033) (lf 1144024266716463128) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 1035945575461994582) (lf 6510272597) (lf 6510272597)) (node (lf 17114833147) (lf 9127706632) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 1026943873429831776) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 7895981169550786134046) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 806221308240166920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326217) (lf 122055186694156) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 9372080988917983051816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1108012517094375590) (lf 1112511164489383968) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227975) (lf 6936768489915630878746) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 8707755000186771390490) (lf 286739)) (node (lf 95119098552453) (lf 126455380754476) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 1035937877001551916) (lf 12819226783) (lf 12819226783)) (node (lf 132506789388457) (lf 1062947930162167856) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 221195) (lf 878294296514854936) (lf 103365904662576) (lf 221195)) (node (lf 33538393350181) (lf 16108011622) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738445) (lf 9298167918430513791028) (lf 14832738445) (lf 14832738445)) (node (lf 2056371) (lf 6493884492663606050824) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 1135014320561684532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080961229026328744) (lf 6641584557038233780252) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832853203) (lf 1080987070099095636) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180221) (lf 639588121490604044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357582479) (lf 1135043453861691459) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 7084360464600666636328) (lf 16845856923) (lf 16845856923)) (node (lf 8657838175) (lf 1062947927477813256) (lf 8657838175) (lf 8657838175)) (node (lf 3195163) (lf 76974404780044) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3342701) (lf 90170691190816) (lf 872488965)) (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 9371972904725949218860) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941739) (lf 14765416540) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105864873598986) (lf 1008913529384468508) (lf 108864268189756) (lf 9961593105864873598986)) (node (lf 15906218149) (lf 8264843990133075312664) (lf 15906218149) (lf 15906218149)) (node (lf 16107962568) (lf 1117002671636545600) (lf 16107962568) (lf 16107962568)) (node (lf 16980549861) (lf 8707556831907562078216) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 1116999922857476160) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 7896017197248293535772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861148) (lf 9371981935014948159574) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138711704186634616894) (lf 8117288045344570212364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1318945) (lf 125354526933016) (lf 1318945) (lf 1318945)) (node (lf 35738221912093) (lf 9150449844055423057960) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 1112511163147206668) (lf 15772475619) (lf 15772475619)) (node (lf 3375401) (lf 8117414147233648443406) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 129753110380576) (lf 2617368583)) (node (lf 92919941079177) (lf 136352327729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512300269574) (lf 8486367060699206123566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091565) (lf 2023552) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687641) (lf 963877533915988008) (lf 14764851292) (lf 5704687641)) (node (lf 61026184060967) (lf 7822230218754297856024) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376307922) (lf 9298276011418640646208) (lf 16376307922) (lf 16376307922)) (node (lf 8658034793) (lf 96766150443016) (lf 8658034793) (lf 8658034793))) (node (node (lf 51131384602653) (lf 131955624009812) (lf 51131384602653) (lf 51131384602653)) (node (lf 2023615) (lf 9298167905236374257692) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344028) (lf 1117024664285020260) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 14167680482238421270592) (lf 96766418878476) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 106113677910169) (lf 136349911810076) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100906021021) (lf 9298167911833444024360) (lf 139100906021021) (lf 139100906021021)) (node (lf 1062977070778040484) (lf 16577151002) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522875) (lf 8707908115977032499214) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188972293469052932) (lf 13087506460) (lf 8707655926492527198244) (lf 1188972293469052932)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 647179) (lf 7822257255745224917044) (lf 647179) (lf 647179)) (node (lf 132507057856689) (lf 120958292443228) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 1062958372301406278) (lf 14429708439)) (node (lf 35737416605737) (lf 9150539907251877609496) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 1035953272043389028) (lf 6510272537) (lf 6510272537)) (node (lf 17114816747) (lf 8707754990291166740488) (lf 17114816747) (lf 17114816747))) (node (node (lf 990879889489084556) (lf 1135030259721961539) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622837) (lf 9371954882630858309662) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862875) (lf 738665109102297096) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 9396289548) (lf 3260685) (lf 3260685))) (node (node (lf 1368227) (lf 116559507521576) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 8412499018511429255212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500754985) (lf 135800424349728) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162443) (lf 8560081968405024210970) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 8707854079378573721626) (lf 1106053)) (node (lf 125905692565637) (lf 139649520484396) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738356162593) (lf 9150539918246993887276) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803241) (lf 12617441340) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206988891270258698) (lf 954870333587488792) (lf 122057602613296) (lf 1206988891270258698)) (node (lf 59927477755949) (lf 16644964472) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302181903) (lf 8265006138411358617658) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 8559919828922833928200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 1008913531397734458) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 434227) (lf 8412471988117571960860) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 9150611997831264501844) (lf 16846151899) (lf 16846151899)) (node (lf 139104664395965) (lf 84671790792716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365609119) (lf 1144052856904466556) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026797) (lf 1080962877890134056) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321697) (lf 1112473779751305228) (lf 6510321697) (lf 6510321697)) (node (lf 3326235) (lf 8191048001141289992206) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 96767761055776) (lf 2483134469)) (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305052832) (lf 1144046258291195948) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 68726792429613) (lf 14899634270) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11678113926) (lf 1144021518205829148) (lf 129754989428796) (lf 11678113926)) (node (lf 103915728511141) (lf 8264852997332330070040) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1080981571198697536) (lf 14698586323) (lf 14698586323)) (node (lf 16443547829) (lf 6493974564656153624584) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 117661167542358) (lf 51129505521691) (lf 51129505521691)) (node (lf 466983) (lf 954873082634993692) (lf 466983) (lf 466983)) (node (lf 139103322218715) (lf 9371972933313251541088) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204243140798) (lf 720652913575460876) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 35736342732825) (lf 138548666662936) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810925) (lf 1026930677478359080) (lf 68723570810925) (lf 68723570810925)) (node (lf 59930430972003) (lf 98415686828044) (lf 59930430972003) (lf 59930430972003)) (node (lf 3211569) (lf 120955809267726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 891800695740088352) (lf 11208302727)) (node (lf 97318121808009) (lf 15034024032) (lf 97318121808009) (lf 97318121808009)) (node (lf 1035945575462789314) (lf 1026930677881012270) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9298240007368016167084) (lf 1062958375723958342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10182981059645553180690) (lf 1116999921246863400) (lf 14899069022) (lf 10182981059645553180690)) (node (lf 11879702695) (lf 900825488791437336) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 1008922878186094676) (lf 6376054855) (lf 6376054855)) (node (lf 1121531563521933496) (lf 103363220307976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 1008923970718318603) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076653869361316282518) (lf 9150611967044938924060) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 1117024664419237990) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8560081960708442816524) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938201) (lf 116558836432926) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557073053) (lf 9150611973642008690728) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 806234503990509600) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 87971265249306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325701) (lf 13087703092) (lf 108862657576996) (lf 92919001325701)) (node (lf 12550791341) (lf 16107880534) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 900825490670485556) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 111830139851395718072385586) (lf 122057804071006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 270361) (lf 1116999921649516590) (lf 999920072146010204) (lf 270361)) (node (lf 1369129474381430824) (lf 8486466127796380549144) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8120868889) (lf 1117019164847833190) (lf 8120868889) (lf 8120868889)) (node (lf 9372081034554964132026) (lf 8707863076682223829000) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282853224588) (lf 1144037463741677664) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416524441) (lf 7822194198753371848744) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 9127223304) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 891789699415851020) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 8264952087519248678956) (lf 4228341791) (lf 4228341791)) (node (lf 1621361843598311464) (lf 12013830180) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3293515) (lf 8117414153830718210074) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 8707863086577828479002) (lf 1204359)) (node (lf 8412490009117514285188) (lf 13423198254) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 8412724198492798189612) (lf 70922862469153) (lf 70922862469153)) (node (lf 8855486620552901755048) (lf 1112510066856788028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112160656171140) (lf 1116999920173121560) (lf 11812208688) (lf 112160656171140)) (node (lf 59926403915789) (lf 139654620758136) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101173961) (lf 1117002671233892410) (lf 15101173961) (lf 15101173961)) (node (lf 8121131061) (lf 78074452492296) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194837147) (lf 1144021520219095098) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466531) (lf 9371702679952213475356) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 1144046260975550548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 8707556834106585333772) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 122606218043535) (lf 94568200896536) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064504349) (lf 7084387486198430908456) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025212065) (lf 846775145632071692) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 8117288046444081840142) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 792721502729797664) (lf 11074117765)) (node (lf 26940786647049) (lf 125356808634426) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 6862999539014284247086) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 15570722920) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 188435) (lf 131954482855966) (lf 122059079008326) (lf 188435)) (node (lf 130304812916909) (lf 8264898033328603856920) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698569875) (lf 9298167925027583557696) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 8707583853505326350344) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 136352865214584) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515687) (lf 1117002669220626460) (lf 1515687) (lf 1515687)) (node (lf 139103053766813) (lf 1117024664016584800) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023808609) (lf 90169349013516) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756950164884652056) (lf 94568469331996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187757) (lf 7896161319033439420456) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 846775145766289422) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375413) (lf 9530359822) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 8707908125872637149216) (lf 13355835527)) (node (lf 128104447385737) (lf 16644636792) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 8412670156396781273134) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007367613317292) (lf 135802974634054) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 878300894926897196) (lf 15570305128) (lf 2080579607)) (node (lf 105015240155279) (lf 963880281621315608) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108007568553951382) (lf 1135023667752697940) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523849851) (lf 120955406614536) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186381) (lf 1117010368419266646) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 9298275991627431346204) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701855) (lf 1135043461646352504) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 8117414146134136815628) (lf 3211529) (lf 3211529))) (node (node (lf 1008894837821505688) (lf 136350046027806) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971885) (lf 9298194933431208296488) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108013067185963206) (lf 12013797408) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3522881) (lf 6936714446720102334490) (lf 3522881) (lf 3522881)))) (node (node (node (lf 756688309476966532) (lf 14362894422) (lf 129753378816036) (lf 756688309476966532)) (node (lf 15772016803) (lf 16107962464) (lf 15772016803) (lf 15772016803)) (node (lf 1794243) (lf 9298023803242437673012) (lf 1794243) (lf 1794243)) (node (lf 2007251) (lf 129754385465452) (lf 2007251) (lf 2007251))) (node (node (lf 101715631349897) (lf 878307492533633076) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 9150593950447406153752) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549304248956272664) (lf 1144050658216755320) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 70926889492573) (lf 5682236762817187397644) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022421519) (lf 1144039662764933220) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 9150359772062875484200) (lf 1531963) (lf 1531963)) (node (lf 1008928926708973726) (lf 891811141637423112) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3326223) (lf 990868891218182156) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 139649252048936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 7084387488397454164012) (lf 8523341855) (lf 8523341855)) (node (lf 128108608659625) (lf 990890335318802468) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227993) (lf 120956614574106) (lf 3227993) (lf 3227993)))))))
set_option maxRecDepth 524288 in
private def p36948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87a92cc02104351e363c69259038149f69308696a4f716d431d522ba4561e3293cc4cd14d549de07191dca4eb29342528a44a4e703ec9125271826605f42c8911ea4df1d7c3c1c8550f0501be07d806e8ec3211c3b09224a4db03cc0f147b9869a10c2037c03100de0be43b088470f7149ae3b7879f038d49a607b80d48f0b211c3c25267848a499607c9225806201ba2c2c5850afe02d425a9224a4c707ac1105261889218c4242525f8c621a5a92ec0f508d606f492dc78d24b3214c3cc51cb8a1a472a3d0c7d70f4146d636491b4a4af063490a525581ea00c4929c0c101a549462ca8d12a49f121c2d184a8a49b009c242524b8a3204a2924c1f10515491e01e80ff04b60222916c03f245949162248696a48707ac14152418b2248fe07d81c6a47707ac10d4ba582b248ec04f4b9b974a0e545cd523d8b1614ba91dc47b024d48e600c812aa46f120c1455235802e027a919c2ad1045487e01f81eb243d48c628c812c8fa320dc3e847738fae1dca8dec0f300d111be01080b688d711bc23591bca45f014c05b522d855a02923cfc8370f3d48ae42987b4a4532154402522781ea06f2912c05b09c1488e9099221802e02d290fc2ad043548762868580a4370b3405c52198d621c7290bc0530169485628c8126a427123c0b3809ea42300bc04a520f88da47c22c2c6c90d8a1612906c47b24171b24362857ca41307ac0155207868e1a4c2f0520581261da43b5885310aa1e343af8113001201aa901c16903c94806017806aa3ff0ca411051fd870e04a23c9c8370f2547ee0f5828aa3f306542c051f78482453a8fac195016947ce15581eb043d47c68f18094a3df0adc18651ed8e0e0a840ab863d221e025a8f5c63d23d320b440551e788f24796190831f0055478e887863ca29b00bc122914c8f7720643dd5107a20e116a8f0c48d2279477e0458035028a024a8eec08301020ddc08251db831e064c1ab51d9806a0264887863a905b206441651d7890615fa2b7c6f10d8a15bc39851d581d6137a8c3c6c5081a461a39ac6c50e69474e1e686ed0e39474618d836d0661473e03487758eea214c3ae51cd86820cf40d651cb8b3e15423fcc7f908ed4576361915ca39301ac8e3c8470ec11b7636183750c2a1b728cfc6c30db921768cf885ca38b1ddc414c855105144be361912e8db70dec89743838c2e1b6a18cc319021e0e0a42fc85f10b91b6e36186daa38714240c18112a3830d3421c51bf83b210da8dec0c1022546ee3f18826a373044c8dbd1130ed1457630d915ca36b12d427051b386a2068a42dc7e7108e1de23efc7df0fc2216a3e5c85f0f9508be11785e2a36316fc34b51838d86460a8d7c6af0c921c6a8d6c405087146ae30b883ea3531a3438f51a78c1e088a891c371080e0c2c21947af848e0ce489187aea34b1acc19951a382aa3c6a8d0c6c50dce1cc28cfc85f10911d663ac87cd07011ec641e87b0a33b193c390519b8fba2136427884ca3331abc38f433586360cd2425c6e70e391f0618d8369066106a63e0884a834b06941a681a8a32f04f47885195837e464e3b5919190aa1e6a8c7c6af0c92172c8c6c68b0e35462e359871ea31340547bd813320b1207e41e881e907f1b0c356836f0dad1d6e3ad883f0ced1f0642c87c0a30f1bcc39a47c58eb61f1419c5185846e17928c1c6a70dad46063478356a2ff1adc199517d8d8a104439b517b863a1b143798696865f0c6c197433386360cca8bcc1690e3945de84d86ff212945d6371838186320e028b9c6e70e6545c6317916f83d60a128b6c37701ce041a3c3c8370f0d2ea625a84ce8e4b144c093432d86360cb2390c7250cf61c82589cb13171e0e7c5cf4ba786c60d745c745d58d92039c25a84de8b9f1b0c35486da8b631a2c2e6443b975e2e9c2798ba884671b1c11985b10bc1042e2e7867d0ba9040e0858341020510de21d833d086d45ae5d98ba90e7e2eba8b4ccc91abe1cf46b051678d6a172a411c03f22191d5e3ab8822a2cb0b1c248803f0141458e1a58432a2c30dd436e4abf979a1b0c55f91571799116e222845aa2bf1b0c8aec3790db9456e1b8837703c5134e2fc882910aa2082266c4cd0cfe134a8acc67b0d1a132a57dc2b9014109ce11785e484db09b419f82728db70de436d4af595ea2bbc57d84e715fd455e1bd86dc95eb455457a84e915d5455627684f315d1454e11b85ab0bc1454635486d4a29f00dc148914d812a452e17991498ed621543db5147816a02dc041808101de103c1bb9106a28b0da421a51438ede202641b8808a2831abc34b513f8066090c035513d8c5e121289dc67109591eae40c87aaa273014489bc2d1015902560458094a26b006c89651338cda1962898c04b00d544be35386d8815b0234056512d854e4432895c2db016d44a6010801b224f09940415125810602041bb826a8fc7214c3f1512390be1f12890c2570105447e07a81bea23b0144056511b84be020a884c4130dce442288cc769222f214c3ba511581fa0d5a889c8530f1944463c788550eed443e41688190ee1443624580a08f4f1db442387a6a21711f425451098d8a15dc39a51078d8e08bc1ab5105881a1bcc1c8510386e607540825101846e179a5f1cd570bda2f8a87fc22f0bc143f607384de80c3018422f4ad389020816102820f00550d861ac836115a5) (ReplayFast.packedGroup 6 0x135c52a53878fca4e1670f8098a70708fc96a53818ed202628d8c5c32361207e2d585e08673207c19c537f816a016c1ab537d896a137a9b9d3730cb54ce624e9338a39347243bc537b8f2611da9b9c66f26e50df6195837ca6f314249bbc7f90f2e044a9bac5050a59445607f9114a69714149a553738ba219729b8c77301254dbe2ca86cf1a214db633785c50cb14dae1669170a6d3102494953678ace4d9640a87e8a6c717dc0fb85f2a6c3130c06a535fa40211449aec7e30eb94d6e02c8080a6b3030409e8112a6af1bd41c8535586ae03b607480ed00554d4e88b80aaa6a31e4c3bd80aaa69f133c2a9534d8b7617d29a5c5890a594d2688880b0a68f01640155345819200aa0f3c6ff0c790056142828703ce0dfc00a8791022d49b620a926ca6871ddc3c793418182044a99fc4d70eba1f8c22747ff8ffe201a430c03f10c14cf6401852ca6774b9403f4861855a02723ebc72f0fae218299cc045226d4cde3e687daa66b0b6c05c40bb80be0b3405d5333905e1dcc99541158a0e0452431c7cf10c54cc623a852ea65f006c142532d81fa2152993d1130a0e4c9c089532b82a6025a994d1130a0e045c993c0110f8d4c962648532a647141c0608116a6431764228531f88a2199498ec8390fd54c6e0178092a633142441b531785b60c4a98ac04501554c4e14c9210a6230a648e1530f808a01a2986c04501594c2e26a844ea4bb1f7c385520780be02ea8ecce1f238700d404a51b980a2455626b844ea28f0b4488e4869830620c400480aa90b318a4168866690ab0944130835690a70144227484f80be02d2423c0450ed2445c056484580b2111497c4365805e0d92421c053228d2106098925c907b022c8ec4837806a46e2418c08f23851fce35c84ce8da713e48aa45db8d82176a35ec6bd0da51cbe35f872e8e5b1afc3964119811e0462088c08f0221045e0478116822b023c08a444d887e1132228c43f08a11f862f58cf88227023c08940af811a02ba193c317064d02a604680a88163023405840ab811a02aa227c43f089d024e0458092812f022c04b4099811602623e7c7e10f9d1ece3f087b28faf213c3f947d58fae1f523d6c7d70f591e5e3eb87968f171f5c3c5477f8fae1dfa3f7c8550fdd1e9642a87a4903b20f440e481990b221023e6c8590f99203e40c88688fa720643e94801906e200200ac84700291ffe42387fe8fcf211c3f347c790a61f1a3a9c8530ea51fde42988308feb214c4074677908a19da3f9c8430ced11de3fa84768fe31fcc23b47ef8fe211da3e4c7f708ed1f1e3f7847686731f2419c47558f8e0ce200ac75500291d4e3a98014a23b125c046911c8db71b0c36d422f8d8e08ba8eac4bd23a945ce3629172a30b1b1c8c24ba786ce2e9a8abc6c322ad45463619150a2c31b0c8b051538d8e454a139c6c704e5117e222845e88af111422b4061888a0182398c6c50e610d861b183608e671b1439944c1888e130236bc6c30dad1b5636186d48e6f1b1439b40c98642032236cc6c30db10cc618d83308bc71b1c2f151018d8e44022f3c6c70bcd177e36385dea1ff1b1c87f45e18d8e17822f2c6c70bc91176222845c88b3111422c45b3889216ca87ec6c921f9137636484dc89cb1b2427244df8d92137a271c6c909c51a263449206a2e30abc8b845cf8c26173a984c2db031202e2983c05f22554c163338569106b20d440ac837102946e60458139018246e404c5303854645ba980c2a3043d4bfe10d86b70f814a8604a876b8ed6215495052fd8e523582968c51125a14bee3678a96a5f300f4904418b84c209440c5818706ad4bde26b8477089e1fc442a87e485bb0b741ab4839903220e297ac2a305b607ac141916f0c660e4405c52f38e52199a978c2d925c94bbe24792e8a5db1bb414452eb811a1d7c3bb8069015603cc0bc81dea5cb015497252e9854e028a973c1df03ca01fc0cb8191085e4b9602b835686cb480403483650f5d4b8e2ec85f2a5b300c496c52e1891e059c96fc03b013d1d9e3eb8766a5bb057439252db8ed621543af92d981f201a2044c265010f021c00b8088a5af1c1c29752d580964802969c0fb0b2e071a112c04b25190876112801b04394b462878696a59f099c1ab478f90aa1e3a924c63124914b3602e82e10175464629781c7100b464440252cb8c4a188c2d585e6a56714640ce92b29fab3f547948f15026e3d7a7eacfd5026605347fb4fd5a08605047ea52c9848a4892963c75f1c3f21543b54e1d9c3a387c1ab52c5883e2932961c41f0dfe2942960c44709094afe0189130a57b00c494652bba1621bfc85d52b982aa04ec7ca52b78516441618e9104a56b14342a652b3824e4ac600f80b4a55f1bc439a52ad8e0e18f2955c02f048a02548a482f8a40b00bc90252a997ca2f3c39f8be6a54f09e424252a5a2920bd2951c2e306ad4a863af8068a53f1b2402d84e2a53b1b3c7c04391863a102c1c84f119e22052c09a814f1e353c4694e815702863c4294ecf2f027e3f6294dc70314a14a663838a50a52f294c524873f149d4a562cc852ea5270c741c84fcd8e021c1c7e644e18d921382948c79f03794a3e20c82f4a51b03ec034528b84f61212944c2ad250f07ac14447bd8fae1ef2942c1e103be0dcc2195259802e4962941c4b50d2d21064208676a503007c096527f8042)) (q (ReplayFast.packedGroup 6 0x2802674c2a1053e419a671cce321220a6c8374ce3852a0a4483a4ae5851e3d1a570ca0b141213b450940a9808a02a256fcadf19c62b842768ae499c713c42778cec95bf338c56f84f919d1085e10b810a841f083c135550980a2125c05845e38bc62ee2a83c29905260a5c79e54478d3e511a42bc7cb10ad5416241847b014a006c14454ffa9fe0bd2a81c13f012d540614e8f3aa9ff47643db54fd8b7637daa7dc0c11a0153e6060813b1a0153de17a945b2239341688b911c9a034f3457ad11110611b4e57a86d31a0213bc2758d109a03341427a8d268da713dc36984f11a0153d65dd8cf10be233e2a79c4c929cd53c60ad94baa9df067490b54ed853218f2a75c1790afd53a60a085070225539e0a994b30aab450c296454f8a9e11ec2aa54e58916027aa71c2f50f6e1ed470f9117012a000405454e1826250c2a1ac2d12869537e0998299012d537620784110b01536e1c6838f0e65536624584aaa9af00eca1f54d58e5215a2a69c16b29a30af405154cf8032027a8f1d1e301314b9e0bc8197032202c442a82cd25ce072c18654cd8a3206342bf53598a0e4d62a65c2b5299318bc14454c789924d2aa62c4630951530e3948b50a983062405a54bf8312485aa5ec7710efa025400080aaa97711f423d8387297304aca5bc025051152d670f94b3806a054c049446b81ea04c406080d50f02445c889846aa9630e1c09554af8a0e51d2a1fc491287d197e10d821f0c1620fa32bc65708fa197aa56c2370bc108c601591e504620d5a374c6e90dd61212a55c0170042088aa54c1930171529e24781670a99518601b85bb28c1529624385a30959528e2009292a943017c05b549f882245caa4ec6b30dda4a4c19e840922e20cba679c73d07ea108a677c6790d0e133a5dec11d07212ee66778bbd177217ac5db4cef99e617c42f78cee99e733dc2f68cf2a337466c211549b8cda526624484a6a47b141491e5497806e0a7c04a5465887e5192a4ac5f529271d5c3f552f5a6124bd2a48c2a303d6120c289851122de0a2416c9292a91f151c051548d82c2028aa45c7c7104e18f257dc03f15f552268eb857d08261ccaa43c7b10f8552162418658a9070574a40c5130a9951fe017947d829a024aa3dc16727c151e6289812aa8ef1be42a85353a6a61d72a3ac47728e7202429554718d861872a37c0350272030404987690eda1f8c3c2946d889e50bc27780d4a8d74d2c2829438a8d305ec05554678f5a20baa32d3210c521fc29cac02f2729518e01794618c76443c04a545f8a0e1fba9bcc0c126f106c60d882f4a8bb0bcc057945ba22e1ed2a2cd11728a1515e3769292a8ab00cc99f538d89224e32a29c2a728a5067e0cf80b4a8a70b6c05080b708fa008414254378a2e50da3e4c82d0f915146028849701551fc63f387f0a89f1dfc9fa542b81f650aaa26c2d1015d210e02c845b1086116289bc49d226d512e2478161013d512637f85990a65511e1ae86bca85300eca145443a8860352a22c5510a9a1ac43748696a8870024034544181825022206c6f3081a1ccaa1fc2c1014150f640087e8a7fb06042c693fca87703543c3876300d150e64048476a86f18cc242543582f612740578665286720e43be446b808a11aaa18c031008a4a343af875d0f1e445c235538b8f1e4e2a93bd277010150be273844ea85b4fec057542b808a4ffaa14c2a70141509e3f38790a84b123432c542381de138aa10c6290c754b3e029912a84a7094c967533d8a0e50242c691132679507e28691e0a83b12643e342dd816a0b7405b541b8f1620329d4c1eb27514a8e17092a2a83313ac0df42dd881e0b72a0bc4bd09c14dd62c69374a82b5044112533f844a012c249933ea82714342a554118ebe387c98d53e9805e4fa4112540f841600aaa06c7cf0ced502e19e81a6a81305f4a03c50902254e560a2939525194c8624a9320a80b141c0bd811324b606faa01c50702f64d44089540180420882934c4c924d14ffe0c0859127fb4fd40df93fb8f3e1dea9fac49b27e94fe6081899888d705ec23580aaa7ef030406a53f5830202aa9f9c051092e05ec09993f18156446404953ef83d64c029f6c36d02114fae07d930ea7d31d7c70f91dea7cf0a14144822d27cb102417253e389220b1c01f80a4a7c3124416080a2a7bf024c9eec7870edd4f6e3c28790a7b30a4404a53d783e216ca9d8c6ad27614f560c18836a7a7135c2264ce78bb2339a9e8c37104d54f3e16b8284a79b126c0c180aea797065490b53c989ae4d2c9e0844d892a176422652fd8d9e4bf29e1d17103d60a2420482e5067e08b49e153c7818204e441853c583e217429e1c21b043e172419840d9804a02f410d832301b14f063f38806a77f1eec17953bda5a21a5c3168484a7771fbc40853b98a3a0e3c09553b789364c329dac2a90cb14ece99c877500cd4e4624d9390a7630dbc36c53af804a087a9c9d39325a94eb61b78330a757216c88e53a9855e087a9d3c5110a264a4a9d2d2c724014b6e96d9210a74718bc1548284a7431db48e39264a73f01143b5539d8a361a5a9cdc48d0caa4b06389870d25a24b0434b535f809612542ec935ea73304e49a0539780961dae017815301f21dac0495395a58e024a9c9d2c724214e460c180aaa71f124401d938d856a02829c5c8110acd4e268a5809894ab) (q (ReplayFast.packedGroup 6 0x14499087e50fd6387c41c87570be616d45b886630e5243545f6907f17eb00f49f74bed8be617dc25084a50ce64d8c0fc8bed06120a945fa8cc5107e32343a18c7a998b33143a18d3897eb177c2f2868b249249841a5851925252fb6339830d0dba30c4a1885de96e3189c981907f006e4d8c04a4b47807644b2519c5d70bb2430c228c46300b2116a0c5c67321c6436c8ab86cf0316413c2cd8a5f06171294540418ba1b6438c367915721c248bc7de849d01fa062c86684870b46493c23190c30bb2014422887eb10722a0486d90e30d9e455c2c790d50a1a0c2c0bc857f236a54f42a5854d0cfe1a348bc430ba186436c87085d9093a49842ef898316e212140e78627198a1d0c33142618b56177a0c5c52121c6436c07f919f099a054c2ca86cf099234440eb8b4680f70984339830706022fd47de8bed1dca062c03d804300a2430c231957e8317433487190db00fa4d7a03dd0e121c619cc86d8a33209e0c2c03d81e503ba12942d08f5921aa457c39486cf19fd01ee5f68ee504c219cc519904f06163914723935d00f6062c802407b9466413c185867304c22fb4772935d039a05e409790e117ea3ef424e90cd21c60c1c7228e470a0e030403d81130f261e3c3bd881125ce4354acd94d4a6bb433487190db03c613348af84a526b901ee86690e321b601ec9afc4cd22be4d76264954897db2fd47de90e10ce628cc827830b060e08ec0228bed1ed644342458823014600b483f812f02ca056485b900501820c9407c926f80da49bc0694bed808a127487190db047600bc0358bed0ebe05e470f8093025e07848af84a524eb1b3c52f4bf584c2433487090e30ce6436c519904f060202dca5080b9032a010c861817921aa4c8424a959b0a0a1ca43f488150ad10986870867321b628cc827830b060e0c0411d90670b463dac1308ee5005e2fd40f1817926be430ca508fbd093a2fb28b6d35d00d92fd6772802f0b46438c86d823b22be1b3c52f846929423ef424e8bed150205e42c790d50a1a45b42bf426184c201f4927426184ae41fc13090671ed6168c8719203216e0cb414d832517ea2fcc5fb915d0e962fe28d5c025025528ce1858307060208ec33990db21c6438493a90c304e617645258a0f2b423b9412b907f02162a1c0fd8a3323562a443a58a7d094a296aad0d131005a00bc8868f6aab3f00ec8865275a4ea3b9423180592aff116c87f9431846616bc1425275a1c252847de849d04760114acf8f6b221a122c0518019005a04bc5f6957f286205e486a90050a3249d4096559fa1c212740178bed02f640140bc92010eba445c9fa90d50a3249d4acec12d004a0a0a93ac51921c60e1ca6d90b70b02107493a5131809644c49ae9320ab37162c8715599a296025aa5ad4b50eed480e2169202ab2f123c0b092de830f03140c38126ab2b0dac196559382ca0272ac8c1410225563e8a18096ab1b095c18a558b858a18bcab655898b92170434b55878d9620fc2fb85f3047616d410e5305816a02dc0bc82cd260956160e6884ea90b11eca4255838e0e18a48f1558186da041a2edc2290b4e176aabfc18117d949361c38286871714741c5924c90a7125c429557d8cda1224255557b89121c642d181690cba15442e485c125a1514e1579286a65f0b6c99780a1002e02da997c2db08fa4cbca29544f89220b240515367a3720144a2787ec95f7122c57d444f8096135c9b3844eaaf3141c09b8112aaef053c2c6850525ad55d601d957385624432ab8c14b013155be0bc921aa9d7014c93b921690a71f8c88b805110a602ac26a94eaaadb07ac1c38288aad7123424186450aa555a60258450aacf1674254556585320252ab1c41f2a85483e14c920eaac31214aa3857f08261bbc399555f825e024aa0ac02f029a5052aaec4b52ab703bc26f55598b8a195aaabc48b29895556040845901ce4772aa9c52f26e34dc440655518d2219f4268554f832a213a2aac555012d553624592dea9030584a40554b89321ca433155498d9e3372aa3c50d0af91f1609f8868809301243e25545a4c60b2aaa1c59b038d550602292d8954f0c94553553f80be1162a9ec0e709c154ee1a6833d021154e610e907eaa6f07dc0fc83baa49b49340955535939e271c27489c8a803005ca005533808a4a82a98c9cf09e6272aa97c025044154b6a00807eaa5703dc4d555298c3209b2a93c4d52a4b125c42955238d0219e48ed9216938326644e080cf138d1d4e0258752aa43060c98a551f807e547615680a0aa370544a8cc29b0131419e247816701453d662bb8bff88261cda592cfa51f7a16ec7dd43b589be1b4a1d7c1e908fe00f402b802a87470ebc1da83a318d92c8e5918bf116420e545924bf196460e641cf8bf297db01149a9806a822f030401a9067022d2c8e5918bf107562ffa5f5cce31eb12d965b28beb0aba2fb2a8bc16907d53006a8b8c0917f60e546005517aa2e2ffc1d08bf2aa2f0e6c1d68bf0a54300bc950551582763fa2a89c0e3035932a66558caf09da32a2a88c0e501c200aa8e7c045239e02b297cc47f25f1543e2dd8f6890d3444c88b849b10d1543612083250405542e5de94a303c554062df92d0a1234f34680877700064e1283ac04500a23a4a837c0eb0055339626b85bb19c9419e3c9876f01313d3635c833299db54047a64a018196) (ReplayFast.packedGroup 6 0x4d7c20a841f209e05a42d184a903c206d4306861923fe476a9afd5ab13ce3dac03d909b1c8a391c980907f055656a4985c35725460e141415301847e0a4417c51d7a1c6012424395ab00f6426c4f38f6b01160e4c14a841b24220bd43b482cd23ae02e402f90c30046008498084850516144c9ab5301a1c6438486a8729092a10fc31386330f8e1cc42848a53200a062421b51d780f6426c4f38f6b052a48443b487e321c6106c1c980230092121c2ce850d286e12148eb81a1032a442c39984370c2a4a5a8ebc0230092121c28684850b3a438402f90c3092a010c98591d6a4cf453416694a0809301ec84d89e71ed6433402490b7052a499c7de81572b56438c390841b0e060bd44e88a51059a05dc0e580b8a4cf279c7b5807b2136012485b8295242250a43b4404993ce3dac866807b213652cc3b4911700924d7c7de523f8eda471c933404980f6426c4f38f6b29661dbc3cf815321c201248029301003e438c91f818902b60e1c092530193ce3daca59876f0f3e438c05a81790312413c2cc93528093279c7b594b30ed2444c3b9815326b2141c991817906fe012405a523fa09e166420f923e809356ac03d909b13ce3dac045802100be430c21f84950ff2189c145828905560b341469300808f011c02455ad80be00aaad5c9e71ed61edc70f84270f6a445c3db8e1f00f6426c4f38f6b005e02540498295025e42dcad581450272413c8028387025243840c493391f7956ae4f38f6b005e1edc70f80930a2631eaad4c32904ba086aad3c59d0b0156960a88098ab474ce41689586ab431de4acdd1c725b1210609d817b083203d4420552189365482ac3d45b05e555fe15880a2a86300fca184841908206f49fd9314aac30ac4052554985a24382a9cc03f05860282a8fc103134d50c616180a4a6a7052488f49e78916547c03d81b5213641fc11f806501f226a44f389eca65f017c427845902f213542b349e786ee041c1a88268937b168425441b5a65e01ec032952919fe41fc0da8f6b00f6426c019823f27b2453c3b682cd238e01ac0218045016e3ef20dac4a100f6426c11f9431209e27d49a992250ebe1d943c787bb13ce27ac20c81b5037642dc4de816b02be43349ac900493cf01ec84d841505f20a3414781fb014642dc1e989e6a86303e403d909b047e50c47de90e30b1e165486a90cd032a488aa18c07b213648943ae9429a22e4d7e99c90e0a65f01ec0329529265e41fa9aec36d06594d4e07d904ea65f01ec84d823f094a27ca980c2f3047e41fa973c0f7037d210e23194a1109e103c166805f00f6426c722845b108608dc016803b007a3dac83f92e7010e08ec8a752e780f6426c1488e451c8e4454827814501321dc43dd82f5083e438a646cc8d01594a6e02c8082871b0e34141527f80a24c82924c48f285146f629090b721c61c8420e929aa2f311f41444cff8c1a042a63dc13920092fb6153932e82ff01340bf80aa8adf4d4c0344453a3be3daa213d4b3219906de8ef904e831705ec802407b98f646f40c58ee5008a438424e8c7b06060bf416684530946109c871867321b601ec43d8a4513da02b412187770efa1de483f8e1f1072471c57d8f6b005e01a45f68627012612140db856f209e298c2d0872921a92fb64f690db0cca17bc5f68a5e98f7109c0c58ee521c619cc86d807b18f60c244f6824320fe2fb493a4c7b861a436c63d89ec88a7114c213818b1dca438467f84a90916121c7b590cd22f246f616d8fbca2f300bc166849d008a4c343bb87791c3e471c049947f025e413c8de81e499ff109c0c58ee521c619cc86d807b19fe12a424390cd05460a9483f90b70e42090c38189fc99ff114c03d830c97db20fc8a8821c88a7109c03d867303163b94181830908a51b2e00b927e88a7442c87090db19fe430c2ec8abf08a61fac36587570bee561c5f64cffa2162a4c1424c8d8efa20e43334a93804208cc22d4453a1b64c0c142810b04662ee2213d0e30ce6436c36784a503163b94339807b084e0bf418190e321b62a4c2298243107e4544a9c4bed848641fa229ca81149e1d0c3a48a9f293e2a72213c67321b6438422985d92186111425084a521c601ec646830d0dba2fb45408a29209e163c330842721aa2a7ca1b8732991b19cc86d818b1dca1294871807b06122a4c63dc243054641fa549c9fb13e627ac36a87490d4e27f2229c4a503163b9433990db00f6114c7b58afb20fe090c1538a92957f1254ab44a93a1c603e455f859b0b2a413c83390cc88a712940c58ee521c2438c33990db005e31ec7de849d008a114c16682fd06064c343bb877d0ef2387c3ab91c70bee01a412180f3012641fc097958703ca2fb4827445383163b9463d8fbd094212948718673191a114c8b0919f0daa0cfc33e86a70bc22a4c525874914f9114e22290e315222a0422985950b1e433486a850d2ac13236870849d005e436c861956922621fac121875720fe0a8c98195870c62177c5484c7b83163b94870867321b601ec16d80b72942005c010804321864c843f587570bee17cc12185b5260241fa5f6c59b15012dc63948d468317062c33990db21c2438c03d82db1f7a2dc4043915724e92dc624e82cd21b6118c861805126421fb43bf80ac831719cc86d90e11466438c03d922f1f7a12745a38f6b0316021c23190c30d9e)))) (q (q (ReplayFast.packedGroup 6 0x564623380890ce60994ac884aeac3f118c92755bd89ae56f22ffc5ab0bfe43fab0ec50d0b3e1532b0dc02f25b54cb628981630aa5215642a8081265a020a42ac05700aa445442a8086ac330f0c1e781dcac2b0634b0a5617854a0e1416c8282ac2b14640ad8126ac2718bc1c28286ac230b24050560f80121e6c3c180d4ac1b164426b84930acd582e2ce84acab5f122433884aaa273014424b95af2271448601e9120ac1300f412f81eb2c0f171410f461f8db219f435485e70c3d58161bd86d89a030b446805555807601642319554ac0700a4142513b891244ea975c04525d55806246854cabff14dc24254258c5e50929fac04527e957f6282852eabf7122415d862f26d957e62429245888e4912945c1610a26122ca7280a300320074945812aa88304c4a2055f781ea57d609893f6abe71aac36a55f1847e2792af7c5d914b557b699095eb8fda1d9c96c55e9887e141424987c6abcf012c8aa559bab361db2af2c62f0509578e0229394a903123ca40535782464d5a974c48b25d1568602295a1226d578633984aeabbf02340289464abbb12d426e55d183a20202a0ec5052839218e148809890630b44418472d87f21b941c088630e5906a6ae881a9288d488691094e4a2ab124c8aa55db81ce0412aecc6e30e153f5609c813d1ef93c467888fd4abaf1ae48e855d58d3617c43efc3670d791c261b1869907361b8c21187df0e11574e30b915eaba31a7c193432f86d21acc19755cf86ea44baae6c257043d572635386d4ab23076c18a472f8e7a1b7c3974c8d893a32323d3c7a7040155262839591236e025aa08c6e50e5d46f60178045282201aa109c36b0d6e084c1994ba58182036a50ec36f0d5a0cba4e4c2cd0625220e2d1854c90871c6432d4427888a111ca9e41b7910600aa03dc18925622e92024c07b213601247728843209e438c20f81b71f7a014c90b842724ee129423390db0b361b3c36eca490dba2a02213c4271ed6012477281b71f7a48bc166807b2136210c82790e3083e00b401e907f028a0a4417a91490131109e0248ee5036e3ef4421807b007619d423394ea836f029c0db8843209e43540c084271ed6438c2c989c900f6426c20f9549015e1dec3cf81450385114e0a28098884f01ec84d8843209e438c20f80491dca00ec245809f2aea4434ada91bd13aa43340b081a4836f01ec84d8843209e438c20f80491dca109c870849d05a202bcad98777051a387c0db959f1ed506de42181b6884f01ec84d8843209e438c20f8427059a5724861911d0efa1eec17a828d0eee387c0248ee52b3e114a213d5c92186125c421904f02f640140bc807b2136438c20f80491dca43841689139143a1ddc21b8e1f2aea475c2138f6aab93210c827817b200a05e4053807b00923b9402c846308b6116426d95c900f6426c421904f21c6107c0248ee521c219d41688605143a021cae5c37302095726231805908b61464ae38675081218140968019010556ee0b190b694670be48a4809690870124772884321aa4f2c7de90e1146656ec92790cd0b2a438aae3c23705c956ee24e80491dca01ec84d846308ce430c86d913900a256be42d932094670124772884321aa4f2c7de807b2136438416885a1144656bc2318467230a28cc86d55af908643542d08a56946728cc53e49c980923b9424d84932b5d210e421849921c1210e0248ee52b76493c86685050b1201ec84d89c900b2210c22c845b1f7a13542eb90e105a2571439490e2ab8b19a441a8564ab8709ac04355c1a2ae457c04349c9ab76493c86685890aae01ec84d90c309ae27247de80512b8244dc87055c18ef21f9c8dc55bf8efe206a4e4c0491dca014c05a94bf031e40142718a73039a55344e481411ed556ee0248ee508c6119c86190db09ae56ec22690e0ab7b163c53955bb80923b9423190c309ae124c23390db0aae01ec84d87ed0efe438451991391f7a014c05a922f031e46142718a749063060c41891112a1156e68ae95b7a2ae01faadac3d7086d56ce05795b1a8b60bd2ad7cfbd1086430a3a7c41b0e061d3aad5c14d012d569e0bd8133015e1ddc70f878f0126000c0885593807a0ca412d821aaabf00ecac9542985e60d7c17a53d9a16e0a547b5535f851e4a3a980c16b28614a0e0ab8096a3fb020430c807ea39300dc9ec4c7b8a2652c2024c07b009219d24f3c7170d2d06d68e49338809301ec84d90e323fa106c85b8049083e413c0b490e1036a3ef499c87771c3e1274168804513ce3dac0179283191a189c9ec8095012641fc146956d18f547f6870807b213606d47de93390eee387c24e82d1008a438c02495ab13ce3dac017930105ea41fc14a90b723fa3234aaf9282a3fb01ec84d89e71ed60a5485b828d005e189c049956d23fa4012941c4871c8a391c393872921aa1674286857d24c215442a687170e224a0a8ffc50d2b4d47f64f381391ed5475e289816323f906d603d909b13ce3dac0da91ff20fe08fc8eb914ea3ff06d487190e10092121c03280b523fe493c254904f0b3a3d6486a80fb0e52040c4dc51ff836a02dc17080b523fe42dc15589e71ed63914723860d0c32118410e90c30652012c8ed9395209d47fe0da90e32b5601ec84d89e71ed60a5420d82f523af0b3405b41b5a1c60124243807b2136391472380170042016c02e91d7216e) (ReplayFast.packedGroup 6 0x188abb8c35506860412bb7c31b063e086a94dc463253531ee0b18c7aaedb4ec410e51ab870e4934141848323555dae22485af09095da689786d90d56154abb3c4610955582e243960aadeb0c6cb7a576588c2129abb1c7e30ed15d8639c81a8aebf1c0420e83baaebb1c9c94b87410e862a02badc4cf0da55d660ad81dcaeaf0c7418f828aaeab1c04b6b57538c4e0b6c98151ef885a47baba8c2db2cb55d3e69a8d510e96330ab9ec2a52e795d3637f96d6ae97174c31057498d6e4742ba3c8090a614dee045850926f64f1aba2c68d0e355d0e00f8458ae831ca4646573f8d5e1c6a6c6c3c905112fd612b8bf49b1336346c48356ae7b0b5c186573b8b46121c2a857398c5218e22b7c0450add5cde37f8a98ae6b11ec2555733854a0c32b98c2a305115cbe2868852ae5b18a4b94572b8b4212bab94c70123e15c9e2da91f28b5710b42d55463853e18a4a315725831a056c1c3924a81bf480cb9195808157127402287690eda445c8e380ab015a037c034572383ca038c0f05721a73a04b2b8fc467095d55263bc87e72371189688a933a8b570adc18a43fb82ae55221b2c6250c4616ac2e940df81be0fec1698364ae3b11e4256571b829a4a52b59c13302fa5aca94ac6ff25295c6628981630aa1394eb468e52a827121c2ce9412a70304e4b809380ae2f1644b60541989ce5062b8ac133037d57f62c695fcae27014c88d57118b3e4872b87c1530dfe478a08bc509022d5c36249967eae1709148985709883e071a0e2c593083e0712b83c6af0ba5452e8a59564ae0b05a42a7570383125bf2b7ac36906ad446e01e911a80f75bd403d5701893259fab7fc0f9027a0352b7ed56d070e056c2418128adf718a433256f9a3d21902b7bc179109d5bd600b94c0ade71b243628582ade30a5c3838640addf1c1c0a1852eaddb135c4a356eb87de09dc1f456e9abae0cc4359854eacdb00f407f966cadcf08b413556e5880610ca929c13501ea0c9492948058e0e2012b71c78f28111d663ac8754adc318a424a87c6adbf18a424a87eead5b03dcb56548b852e1c1ca4556dd880e1cdab6dc17d0a1215a20f6c1ed0b655b6614b87072daf18a431e56d583d60aac1948222ada71414b0656d187ba08829bcc08f26f15b3e20283d708615b361d681a8ad97031401556c9867a0412b63c31b063e0882abcc0032af10836106836b07ba0cb2a8ec48f2a394cf6001933cad8b0c6c18f86810d26172c11056c384b6093c1ab56c189ae159ab5fc0e306ad4a3e14b928e81770bd40bc80baad7b0a5c95652b1833a4ac4096534182624d02b5bc5072d6d20160e388050a65522e314948a8fab1f5441756bb801e036ab5cc16124595ade09b852cad6b038c0628724ad67107c2c981c2aaef07acabb56b1818a04b2b57c1610a26154ab56c147038d55de1c382ab05054d160f593448acf05f42848566aa0b5aac17c51ebaaee1c1c8f554bb856248e61c3815f2976541491c80a4ad5720a43db56a98e523332b3fc08f2cfd5a9e1c383eaad4b102c0d356a3a3aa2112b50c41f05f15a7e029803d23c95a76029805f08d13f6609c814502a63f62a07c219281d4ebe00c93aead370c6c18f8222ad3315e422f5697a20211842f05695a28602620cfc05b033d5a4e28381410a5d5a4623d84830cb50b7602e82dcad1f0b7c05c568d8d8e1b24b45c05f08bd55ae24686572ad61972821c15302a2410ab44d0fd0d2a4452b43c42f04c60c52b42c2bf0e32195a9dac62f27695a0e0a99058ad030afc42153bd891a4ef29bac14d26e959fe28487c6acfb0874a55967b860202dab3cc62f05b60a1ab3bc321063a04aab3ac62f0ca959ce2ec872909ae34bab38c15d03124ac4392566f83d64da2b36c25b00fd59ae35a84ceacd3176455f539d8a3a4e729b4c28926d20a12b33c1390125589e3179626accb009409256638c5e1972b30c47b2cbf120c32e565d8d9e1402b2dc1950171596600e802904354dfe33d868b0ba1476e8ed937eacaf1b240778356acab0f9c08e83eea8e31b1ca3856538c5e0a24a2993c4aca3123438c81692395593e09c8110a5e712649794d598bb21ca46ac564d8d5e1742b09c4672af9577e0718104ab071254aef55498542560aa86c0392a19500e09b9402a80b04dca025329811e4ca2993c08f264d16164278584a6cf0504aa447098e8e1c22227c493089d2fc624b936687470e8c5f853d58a124f5208bc139022d518614f9460a67b04dc99e51ed811647b2893c467224d06a61ae81a8a373125c8dc5571805e55c2235c03108d5540e150950299d30a64674536d85764db2b04c2af2c1144a62339128ac230accb09472f892258421fac3f50e5d50461fc94108bb717b42ed556d855655b2a69c48f29a5592e24580a2a93b0f24a4e5323827a4c8a980c48f26010cbe1ea832ea8a718bca2953d78c624f5a7a6c36d1e99475636491d48ccf20cc3335649953e294c3a38aa0908712344215647885a0c52b22c3310439590e2228484a24301642319120ac831184abe563f8a2611148f0563d8b4244eab1dc463095558e623195aeac6f1114a0f56358a2605742a85633883e0bd2b18c40305c958be1b48438ac5b19fc36c562b84be021ab14c5050acd44f622284892279589e1c394b7024958963fa8568ac4710b40f056218d6e172aae6c03d2b99)) (q (ReplayFast.packedGroup 6 0x4a4c4125879805e0262998c0970ee21dbc4168809266218fab66c60b0dad576e3a396cca90f076c1b995da97f70c9ca43824a97e7180436a919f0cfa0cfc2f04b318c164542596cb2d052a0a448384b2da11e0a6c8344b2b8cf25dea591c6950d02132a590c4c921610e8e59183a316422cac1cb8b2c96430ea41ce8b3081cb0a3c1928b2117f60ecc5f940e381c6039405a4f159ebe04f478a58778e722942c3ad75d150961ce1a8833f020d61c605b840f01695a0ec3896831e6561c60a481451ef51b963728380ad9700f410f836b2d864b94b65586f89924332c36c141012561ae24584acae131664b845869897a03ac06452ef82c24bbac33c71b07cd619602f845ab0c71ccc2c05861864a28c2c2fc7192e09613e162984eb0bb0594a2755ad863e0c8422295acb0b7057463c4047808e1f62c2cc2d11cfd615e12082f2b0ab192ca645853863a514ac28c62f2ead613e18e831b0e3205a41f64b73864a2dcac26cc8f0345612e18f8321309301dc038802ab08f39541208dfca54b4a9404b4b35863a0c6c59a8b2cb08b0c7c317831d05160d141a382e4b0870a34a6458418566532618f831d299160fe1688e48b07b08fc6fb583b87562e32944c0a108fa4a22c1cc347068a0c7c18e82e5050560de18e831b145f28bc51c83a114a160d66c8823f1c05516ea2d928ea9970c7c18e94cab06711d429857d98d261a0418f831b057200fcbec85cb04455f6615c803f2fb148c618e83211baa48c473a420180720802651c03b19455166a2c8768afb30964bb75677863e0c7415494c8a68f0a8c958c2572fb1328e18f8321088a4d1a227c17d0a12113a64bc51925612cd659a83a11661323e0b18c798a2659da638c31d063631e46388ca3072a323a638c31d06360e6c1d68c7098f30c7418d8c79192e0e8465f53bd8b864ef2b80c1332e0160c63cc81beae03444cb8080112811601e0a79806b05f50743b4582d8df247c2baac2a12ea960ae2d785e0b05310342c0582782923d92195c32b0b8e0872c12c3950379608e8a18532aa03170ca80582184e60984119821eb03f1ca4c0ed7cd0fd54a36019928cb0371f8c3c058198e522b9ab74c36d2dd15f2624697c8b02f0b6c152838705055f560be94410a125f52320c147064a0a74380864095930a945645815870e11bc1414725a3aa1c92c09cf6f0e523d9ac08c49509ae579c39487e9102a1592bafc0332ebd4a5628381372529603e0259465892a5192c06d74d21b15d7e1219130ae7310fc28287f18fe2579aa4ac19d266948e637f9738957f176412185bb292a2afa8b6c2bd24711f56025824322da4c82320d75f0faa1902c05c38702ed60260aa98078e0e14cac02c67308d1600e26684c9135560063948b089a4f1b3c26b8d26afff5dbc15d96c488a700d422957fd8eae17dabfdd4670c755fcebf99440a71714249c59398aff3054c99597f7a286531ab3cc4950e52163c26b856a904b0aa4b3c47ad8bea1eb441257ef82fa5fbaa8cc0372a315fd62c884d71a452c066a3915716012dc63678b70afe7159c3cbc797103526c627889b0afdf1424bf757f1a64e200a9c3d38727a55fbe26b960d26ca1132593c5bb16f52c865908b0d03f22c9a46fc8df03f2239abf6c68d0e39279e2dd89e6afd700e40a397ea97ef2fdc5bc81f9183d5fae19280d2afd3039c27157e7ae5a0fec86857c185b65f02bf2c7d52ebd5f8e0fc81a8afc30a8414f907084030c9410057df806a00e479f47a782a20c943d38098af4b135c0be85670a1204d440888130f1e1f9cbd281129b2f12946914d959b2e36541ab57dd85b64e8abedc7291a61593622484790902196cb268658afb300f4bb757d78bb21b3c6ab57d58f1e20442b457c5af8a05dc09357d38f0e1ea2507c5d9141d5f469ae808696f730a45bd85ef18553fde09c8ff6ae670b6cb994e819cfe3a041ab575983125d628d4c67f235137b63948a849bd737ac6f68356af9f45fc1f357cd9072198abe5c0e3034d593e060964eaf931c64b8c57c78aea137a4f3c29f0c5220f2388c71113cd5f16096812707820f2c18a56b582c65ad2be1c6c30d8e19e4342974aaf830a9414251818d064602bdfc377239a0772bdeccf919ea17bc5dd57bb82a204e47535167a2ce1a4426752ff84ae00f40f592ff17e949463819250af731654b2e4d178d9e345abdbc4a506295ed60c685a103c15ece24e856e871b0b641c657b1881e0782bd7c3c1025953c6a7897830cb15eb62a3872913a55eae02c846308b15a160b4842d057e1c641f796850426591abd4c351067e0412bd3c0c702555e960049154af4708c411a8356af430e1c096551782f2475a92fc51302d20e1ca8b812b0e221c5c01280c724be0a22bc1c62f2f055e7e9769368af3b590c234579b8b3a5cbaae7c6db2b9e0792bccc6a70e3d5e5e2da93b4af2b0aa432d579384ca19bc15f9646a76b19c49da57918e0648f29dac48927695e3e2ce913aaf1b135cbc5c58f0e5234a2bc4c30706020a1230fc6230c3e4b2abc3c1ef051518762f3861caf0b126c2b75783870e196c38a9652a56b167495a5781a90a146c8d8577f891a4ed2bbec719091a1972bbdc6870995535624e850903065352bbcc7290ac955ae38c956aaeef0604a28575b89c25d6abbac37b02095dce9d886d90d520882311c6c70d86) (q (ReplayFast.packedGroup 6 0x4b4155817481cb094c07f84a1040a122423d827d01ca17fc56b86d90fba4404ba547dd8d221a2c3ee4ad78cfe19ec3eed53d0d3a15f22ffc489021608148c280e504fa094c07f80fd090e122c16680490fba0bfc56b82fd174e132483c85ff21952b5e2649079219647dc84a47dd890e1284266848908f61f74270868d0d2a1a742c0840f2cae0b5c33a469d88221cca072c48704a6133407e84a1040a1224271804901ca042c34e84c90fbb455c5d147d9aa1e3cfa34ed0bd20f2432c67290c881cb121c24587dd05fe1f74339848b2fbe1224250827d15c60814243847b059a0d8407292170d3a04bc09384c91f6e3ffc9ea90c88d3b02643b49117099242f488e8fb681cb122433983610fba128413e97c30092094c34e860b01c91a76102825301fa03fc250827d09125f0c207869d039e0724339836109c6121c245862122fe2c2cb7582cb15c11a7688082370d260d5a072c1cf0392122cbef80ff0912121c23d93b10db61b64340869d0fb22b7c1658b212fce4204072909c8d3b03fc34e47dda2fa128413e84892f8619cc12980fd040a138c24384cd01fe122c23d8ba30c164ec436d86d90fba1a045b68bb515ae2b7c95187d8976b3db4c098a70974f19cc8ab4ad785962b5a5d1ccd719aa13b466e4b0b8d5e46342e94ae38032007c0414adf82b60e1c09481cf07d12b5e606884d99d2338a3eeccd7109a15745da8cd9190633843ee8cde909b340c5df8d09190a341c2af87dd83f21cec84547d9881e544a3e5c0210036020a34ec0fd25451a6e0a989e68c0f0a6498c45ff853e2c9a13ec253040a1224243848b08f611e4166823b00e208b41808077309609f41728403081e10440f08581025e0124bef85ff0c0e3db47b38f051ec63dbc24a86290b121414046843f0dfe1324a3a460786c202643b788092b32531c84b45ffa12a3d94acc843b85220a64843427d81fe03f4244848708f252fc90b98712a46476c0e481cf23020ccc38d8687019200ac13a827d07de0e8c70c425389420814043822d0602083c129861705ca4f2c90b818f0847138c56f4361b132012217fc4c91ec9094e102820f0942021c180822d05ca4f2c90b8053031e138c040803d2dce0de456f420f8806103c0f1420580b211442318459046e094c10784af040a0c0430282e505fe100c1b0420588a2118c1078205051a094c11b805908b211f4041808700360bfcac882e507e3102414442ff846e1b1c23d94ad0d121a4488a94dd21f9083e102825308a208dc363846300b2116424484870b42128c10783f103b2100c17f43f188a2118c02c84590b42121c24486c7046e0814251820f010e094c1b098a52b8233e42668cdb09ee2b8a1b0c05908c6020401e8205051a0d3419e840f0812629c0ee420f851a03fc0eb94872d1243f420884090cfe1a3436c871b07d60cc41d190bb040f59248b48ba3174d0816228846300b21164244848708f2083c88d803d248e020404191e701fa441c201840f082210241b081d70b42128c8ea90fd040a00ac33f868d040e1c6c1f783a3186e42ea1b0c47b0b0252b417dc69121f9083e1298451046e118cc4f843b010e0bec107915b081e0b92107d89f09161224231843b010e0bec165825308a208dc02c8459090e11ec2d084a3041e10940ec82ff83a60bfa107d8a3010e0bec165839304ee01640408019099a08dc0d7869d07c60f74ae3833d07e2104410785ff0bd2181c56b83610d3645a421187d90f96327c37283810dc6359234dcba31616108c3ee87d9109a1f2ca2386bd0dca1a6c6394ba38e822e8a56bccaf099a2b5c27b8ca6974f1ce46654ba38e8e358a585cca107e6108c3ec87cb07021b8c58584f71a411a760ee812b2f7e103cb2b443bb13e094c22882370d8e118c02c84590912121c24580fd01fe10ec34e85a1290e5a2487e84090cfe1a34199871b07d20b64165469d846e12bc17e82e508065ec221dc487046e1224245847b035e07240eb9103095e456c17e82e505960fc4208840907260f8c1ee858121fa19fc34885d3295a17a43008a63099a10ec6538a6d174e1d0421187dd0fb221343e594470dca31ba21dc4cd08762e8c34e8a5e97472e8c5f28ccf0e7632f25f2c7390e7e32fa5d1cc77195e5f8c656443b88761a745d18b9917ca1b941ac933719e51a765d3869d0e82466c35e58a788c6016422c8489090e122c23d808103c600642d0812d09be05d433f868d0666619ac52c23704ca0b92c51c3490d2a137a8adc4af22b61814b7342ff810e077417f82e4b1430bfc1b896e4986f301461a873d186d627e2318a0484a7114411b86c708c6016422c93cb242e61c40c784df0d221a5488a808704a61782c4ecf6300a23c12c4dc2992b31626614f829920d1625e0248f4f05263cfac4ac0490b763cfaac3d58701595b9e18096e6a5cf164497353fd82924ff2c49c18326b24444a2857f7a966054cbfb58918b261ca44ed8bff150957ae02595eb2bcd623e28294f2ac1b08dcc155365a2aa4d94b065541a38e550296fc15925bd549e64687790e4e1f9ca93857cb11b1464b2140ab8ed2445c99c80aab1170304a74588982d655fac43c1652afd4b760c692dcb10b06742c058838142006c9b4588180761cbac3fc2992b561dc43b7882d1012079c23a971ab0fb213c25485752a7d61ee1b98106904b) (ReplayFast.packedGroup 6 0x3bc6778906b231a3b1a778d523214e08fc77855238482090c76855198b76432aa76c4932f49407e80f81811f354d962c8850902fa124cb60936510220024b7154dd888a11a2a21d443209916c633d85b0a90f15d4a11544d8d221a2c28f5447ae8e20aaa22c4932e712f6e33d868b0ba52f56a228bd50bd62f6aa22c5f10bde352aa21d04f0b7640ba22ad1d50056115407884e2a82f07e483e54038ce6467a9e0c70d0c8a1c4cafc51bd848646f2902c5a1032a067c05c8c6d240a13829ded53b2f954cfe017933ea68b060c9c55111a78e4444a905337a782531a98ec1792f414c161588170889f164422752f183024b9a948c59d094d4a1e3588ba8a507122c4de526f81ee57d2934c62f2cdd4826012812c9a0b471c3c28d04a40b1a3428a869d0b0131b62bf85830a2e1a72613c5f103f2576a60cc60129592dae18d836b06ad2da61db83a518d92d9e5b38c1916d2158c6134b67a40a2d9c2ad8b6aa40b15742af8c1c98eb0e5c1d883a918e932162488c84a3cf5ff43f5519b847e4636122907c97cb1d045f25181806a599a8b4c43f2e19456e0e596cea20f0accb134237846e5a5a384c3f30e11216624e885899b3167c66c510386ea5b32845d1652fb11b961fc86e4a10f121cab3432b84ba0caa6b2c1eb2e61358e23397128c0f03bc30340eb81d6505a692c4992609005604780149a43023c9024d1d89325712684c03124dd341e162957a9a0b00c4a214d0389065112674c6ef090933967ac917d0171338e0ac94e499c31d5c3b24cdfab62451a2aac5970aa931be228848b007631bc302929a8fab00cc3ea4cdd8312213a66cc50d294d335e23095e099ab1684c354ccf8c5212643324cbf887e5b82659c141093a05ec993876928fa00040019402995f0024656c14924d1329e02c911a994316fc9de4c9f891e059c9164c85856a18bc050848500364d5c1444c83af3e197263bc29303fd31ce37f8595150531be23384aa981b0ab4acf4bbf883e42ea5d3c62929d92cae16891f6961701443b54a35893a513242dc41f01f6550a3bdd2910ef5077e0ef987b03c1181e2ba937c84fb3474659873d1a3d03f6155928681b3485c02995d080eb01d424f80fd0946121cae084cd19b62b5c26480d9219503f603a85a10b0e1224243848b01fa3dac866988f21a903f624380750b4209f4864848b1eca127c251847b099a29ac07e8b6d01124b3c132959103ae07447db8ae3051a081609393d51ffd03f6243820500ea128c24f827d09163d9407e85a12192135c2668a6b059a0a6453b97e909c6137404383410cfe08ec12f8333177e034451a427d81fa01d424f85a10b0e122c23e84c904fa054c30390d90dfe14cc406877326560a3414c9591212d181e0a984c90926135cbfc934b051a0a6414f82a110065644834908f0fea5c4cab68adf2c5109f67b78f670dfe141424984d70a56200c3fa856530263db207ec075093e128c2d082050912121c2458f63217a430c85f80fd2ff20a3414c9591212503f686395c1218203663678cf880eb081403a848701ca2e9c85e4075961609f407284af08ce1224243848b01b24f2ca5f9217259e05e403a90952192181c7ff4075899a05e496793cb0992054c42d807531324cacbfc87692002444cc454075a59e014c23e847b08f201d4b3680fc90b707244e340d9961609f4072848701b23edc595876926560a3414c829f05423eac7d2885b1f592ed60ab95189657036407284af08ce2cac5854ba7899a13245354b2b859a3eec3fb82531f7d03661668d05161609f407284870ed203645954ba3806e0252595c035165642c415095a49657470c1468299053e425483c885b885a563206cc769161609f407284af08ce121c23c8b2b10b603cc039807d00f20364995828d2c8e626206cc7810ed216ac995828d05322db401a80d92411216e166885b03c607940bc812f02b654243bb878f17464cac14682992b1a4d647f44ba3806a026414f988b1fc1216e26682cd22c2216c3694b2b96560b3485a820f21712cae150928290b7135488e885b2a492c2e2438489219a0814861827d16163ef49e594bf242e435480281790b12124c26b938a9617433416694b5223917fe429876884fb121c2458f6501ca12bc23382050912122c7b1827d2796485c7b394230b12135c692427d9ed23dac1668f051eda083e93f80ffa63a094a07ec0ff01f901d601e91e700ea5b1207ec20f007a4cec972822d01fa5b0a129c5d90c52125433240ff86aa1a1c3618b2b24160ed207ec34104d607ac01580e9018a078c0ef817507ae0f0414440e581fe0c041298071047617fc072803d090e133407e84a1040a1224245847b059a09f4201840f082207842c0812f09c62c2c0128ba71746173c41f8223051a2ed484b90952ff23d3a5dacbb5177f56647b24bb5ab323da47b38f6327923db25d3c04905fe626c5b6c4c921292c2e23c920895bf3fa484b81831f552b5e26490d084fb094c23c80ff30960c04116807101ca00f407e91150d0e0b94a5f934481ff039401e84870942122c23e847b0f962b8c041805300ae03fc13e47ddada2087a07fc0e5007a128404187cb0bfe1224b62825301fe0bf4ae6821b0d6e172c34292f08bff03942508487091611f423d825f223619ccb8987cb15c6015c13ec2e50806103c20481e10512))))) (q (q (q (ReplayFast.packedGroup 6 0x34ca04eca8115061ce45424073ab025b8404e810107a60ef41ea836d2346073c212917f04260864105822b00e60d2a115c54f0d6e133c22384b9281d082e2668101013a3cecb7091a306da45fc1058219042610940e783d3077a0f54115834b097a2d4a1a5c31b01062b8c02b92e5024a35541a544bd80e6276c4eb8a6b10fa29b45338a3b021e183401584ed0ac612f453249db9e9a2a040db8a3d14fe276c274860d021e29cc25e85629e9b139c279888b14f200acc3484bd897a492c87e4a8f951e2a5a78dc145209d39e623385d09ba704e47f64a6988ce042a51fc73913fd277e201830308712776203873490af0e9cc138f2a82533f640948f1b02623cba127cf17027a3d9204ed58102020f4404e8f4d0d72277c1b6831b03d20414212977b222907a601e824e813b0db404e8104825305248cb409d82020f4c1ea81db0456040409489df07a20f4c1de8f65013a07a405143a782a605148244319806a3fda094d6e11e7604041e88dd302020f4c1ea822b025107a600d917882533cec73c89df03d204041e983d514ae27145308129039e0c6431b8a6915150c664ef81e9028a416a094c3d107a60ef41c983190c6e0e9c0948125090652da1d3c0911ea50c665458a3f13ba1d1434c86e30632215c1d34f539faa405a79dc6ad06da1b6273cc36d1cf21ab436c4e799cf204041e88dd3094a284273cd5811cf25b8479d89df03d204041e883d300fa01e404e8fc521523d4c14f91f320d53f161b68101085a0412534c4f314d13cee08083d307aa08aa73cc36d020e04048d18425039e076c1e883d3077a0f5403e80791cf24ebcb6781251aaa0d2cb7a4e7982020f448d1955f03b6277c0f483d307aa374c115843b88763df41498f429ba7282c50984f3140d29be23f802a93c3144c28780c893bf5b8408083d307aa153c7a683d307aa0ef44ef855108fa03f24efc48301f9093e12796ce86975bcc1a541e986360db408083d5077a0f4c1e881e91aaa277c4f081048a4b46242928f1d029a3f6a520c49b26f51496292918893c359840ed81cf084a445409492890695277e0f48d5502020f541e8966107a60ef49f681db039e109409492892dea0d2e36186c90aba374c73c89df069507a608083d507a207a432b83bd0606080a16ec35305b9149609b81411e650cc67478f5704863cea115c52514dd07a6ac0822b02020f441988f4d03d200f410f49df93be278408789cb0e8a27424f0ca430e8a28f24efc9db0e8a27821a5c9cf1482043c4ef433182020f541e8836d06960f4c5ab93dd107e0414ab5834b039e4b34244865d0952120c31684630e66160419897e92a6a14947e290f3214a439c89c90f4abaf16542c48f86aa6311e4240865ca7bb04041ea83d10cda195a944c55f2cbe16027fbc15329664f7406e422b82020f44116822b077a0a0a5abc1db08710cc62ab97e90ab90c661fb831882030db4198916302010e9e1d395d896a73fdc4e54b1d96a62c745ab4b5396a62c5c2f58b1896a717bc2f88b529fef3fdc4e3523780ca042280dc9d113a61ce44e7424b86ce089c1255015970217c4617410182020cc4aeb843703b607544e393b12a613fde27989ce967f1d1439d8b60962b2c5459f45e38bd2178a3f0c7e119e104061b696d102012eee7fb8bbb209204d47ff4ff7a1623fcc09b90409777053c0a18fd6820304bc7fb84052dfe04045dd81250252009491b4bbb825e5ba49ae8d5313b300fc9444525825e2eec2924563a02a1b3c80d455f88f616022aec5630aba278c2ad89d88abb15742af8a7a9fef0db47fb56ff86da100c7fbcff72de95b8e20281a6846b100c11a96f4984b0db461256e186da5b425b1c73f16c52d3e5a68b4f0e722d42198c36d020e0db419886b717ea4d72b68c1db02095b3e0f4821e9fef19e41984f1582ae04fc6e84d539aa63c540a98ff69e2b354c78a4563950a29cc2b189daad9b0a8c9214b3d967a4aec85b4b3d8e061c048664b15962a17bc59e4d558d8a101cb7a4cf58e7e1d146aa4a8f8bde2a3a3f0c7e119e9468e1b681049aa7054409d91a29aa31ce45e84d4f94be17c44f64c25866219fc0644b5996f217c46124b1d96b217b458e4be39aa6354439d8d32820304049ae4bd597aa2f8c6a74bbb8a52149c53343af977617b467a410186da10041d7843103d60a8c080533185421c1c99856cb89ae21fa1d7c1d5039e076c20083af05464a12537c5251396148c4e3452593a229bc2928a82ad83054c0a890b0ab9b519476e54a389d22a5a1d7c40106da0cc433d867929461adc0f5831b075e009cb658106a7b34f6414b82991eb50ebe0e781d506da0cc420086792dea19eca518127075e041a080c36d0662040435b95ccad2f215c372568980621324b7f566fa95a117a6f6c58f1bd921a60bd88693061599e889879925cd58a637f8a60ac4f1bfc91e560f83024ffcb0792e6abf360b4a0955e183025e122c2c59d0a1a0654b2d91ff0b0a527ca0955d18c5e0abca2981eb0cb2196c2e485c12f3e1bb492286970a361212ae2c5132c85569636a91510d4e1952935d47f029a49aaabdc03b0141559e0c08a34a5130ab494455438dde1cc227dc4d70b1e13eaa92c3250009548e11682e4a53f213c94f80b4a31b151c1ed8720840718bc14341fd8066019a002c203000a07f2853c6f526d1) (ReplayFast.packedGroup 6 0x17ec9998ba68bf75fe473b453fa6261da43f196291cc2579c72841e780c60e7c33a83450d1e1ccc349834703ce48bcbab94a10c4e11f488585e70a7e18546bc802f0bf647c430186610e7629f22fdc02f23e22a143a28a9e83cf018c1cf8675068a1a3c399868103ce14fc23d848723f21c6c7378e770dfe162c541453f8d2a0d2425484611cb2481427095bd1ced079e1668063068a1a3c399862903ce20cc979853f08c2481471b453f895211ec8fc8e3683cf18a470f88292422079c29f84a9249e01d46c0453f88ce35e21cfc09b1b450d7e1a3834506760d2418e8321025a16046ca8dad02fa1ca42c98b6e84d31984525409b80c638242fd8347067648cc134809b056237dcaf88d788137018c70485fb2466026c70a8e09068e0cec1348df706be08fc6bc435f86362dca04dd2330136012470480630bf638543408347067609a43478345063a0c6c1af871d086614fc20d839e8a7f1c8c6c9435f868a0cec18e831b161e10cc589409b80c6382419d923309160d1404d95ad0d3e008c1af80b904f21214219853f068e018c70485fb067609a43d99837162227aa3d9c53f068e018c70485fb067609a43d9841b166a290c391c23f1c0914fe34786810a7e1c8a3d9c0631c121a3c34a90bb151601ec0b392050a3d0d7e0318e0924661a7c1a38693013656b42f385fb067609a43478681068a02cc8ad87330e3a1ecc1af8b351c290d7e18e831b05da0d7c58847b38f6660dc58847b3863a0c6c5c28b9f175a2e3c5d98bb10cc20e84711469f81360d1c2fd833b04d202d48f2915b0d3e39346bc8e15083608fc464469f8d021a3c38e8e011be6381420d8701126117ee24586930d020cec90b80532af600ecaa6915b23ca0ab415885d3110a17ec0248605a9fa38fa2fdc68f0d020d148fe87330e3a07241b3834b9c9a2a2c49789310e7224ca125ccf517c5082e3f1927e80c7018c70440a98c965dba031c347068a0b94347868106760d24054824b0bd2370cc1f806306963a0439986d704163a121a5c0630152092c2fd84511b860d1c1a282e52272614472b406380c602a412585fb08a2370cc1f85e9068e0d1417286350c0a12741a5803b0d3e28ecb6298468d3f1764512434b8c6a17a434986810b96389c64985d90695181631a85e9068e0d14172831f063a1a7c3d9828b0c4e18123d9c03b2d891a7e31a85e90d261a042e68e03048216ec5c346059b6e51847018c930b6a18ec41787732385082e10584a50c07288c514873f145517ee054824b1b8635e4122804515a63922236d10f284102a66e183470d26179c344866d0bf6180c2eb8063068a0b9419d831f06920c740548ca300b2324c22c834b1d0636d44ed8deb051611f44de98a286973924168849d0c5219944198e1f13ee368a054cd79068a1a243368063068e0b94054424bb08a092c0318dc3068e0d141728d790153392402282d115a602a417a823f26721ddc3be8e1f105220e4908834b1c0a380420f974d10b2375c6ff87430b46288a1a5c46d0c5221643028db924f60d2a302c73d2dad11b67418db5083600fc85b82c32edd116e6c8802f23e2025438087711c461eec155983505f102a602283450d1e1ccc1a3833b06921edc3da8829222e4ce405480ad1d023a140bc846d0936079c73b91ff1cdd092e031824b1c7e19b423386930d025d2c1b3c68106761b62125c06500c600f4649976f0c96116c12596c486bf28641ca8a1a849707cc1a3834505ca1a3c340833b063a0c6c30584330e3a092c1af8b851882311c6278c5106b61a8c3d9435f863a0c6c1b3835f0fbe31146258c6b18d20e5434f86048fbf0d7c18e831b0fbe319c6248c4304520e6c3518bfa8fbf0c7418d87472bb642ec1cd8c3e86cf2e0c5c495db1715092e12582ed166a388c1688dbe84970d143478733063a0c6c1258cd11902334c64e8cc717660d9c34c87b3874218161148bfa849718145288227063a0c6c1258c7d19320d6c35183a117f5092e34c824b0e721ecc42887de8c0b0c7418d8b8f173e2ebc5d883a12ec1116e031803d05565dba105cc5917d2316c32585eb18ad018e11d806306760d1c138860508a22e32031c6050d1e1a041a2833b0cda32e40318e111d0a116c219871d0416388a22dc2ab3071084e245953880c73824302860f0c3219b465c831b00c6116ca55804304762b4c1a2868f0d020cec15584330e3a084a569c2d1093a561a031c6051972097c1a3834505ca0d24031831f063a0c84c1c8ad3051532e61a3833b04d2114411d8b8d9c1239246e18b8d1c4d18163028688994b193c39c8930992700f4b634ba3b07a35e25cdc41b05e92c466f9823f1ae92c3e18e831b161e0e64c1d4b0f863a0c6c587839516212e36028849705a2561a385d6970e152d4e18e831b171e0e845cf4b35863a0c6c5cd831d06360e6c1d68b8c873f1c0459a8c9b073e31fa545c41b083e376a543c4b90e59290e6c9820b1ae928f6a7e8a87141a2a2c18385ef0e5928ee43a95870086479251bc2e706760d142198e7d041638824fbcba31bed276ec2c841f29c605e40bd81812461275eb5582f28e5b27ec4fb85eb13e9158e5eb8bcb17b21cfc39644bd9986324c1ca8ca48973466c1a3834506760d246c482411ae10d2e01f96c6845728dc1ca8a42842737246df820b883660da080ccb90e8e)) (q (ReplayFast.packedGroup 6 0xcecacf826f0dae0d1434787330d120b9c18e831b17ae2e845ca8bd317b22f2c1ae85630dca0fe4330873f0f9a2e1c3ed830308422eaa054c6710091026e04d829f054237ca04dcd9b053a367a03cc42d0201018e04d80a900c61a4c3478681068a0cec18d86730ce21a2473d8e830e661b5c03c826929420c0417e85cb097a087412585eb16f501e6031867306761a0436b83450d1e1ccc25c809b0ce242dc7418e7b0d1202a496780791c921a4c2ec84bd06120c1c15b85cd1c022ee412184a522d62f843a08bdc897b303c6198c31094a1cfc61044b980c6026c05492cf00f239241a3834506760d241c984b9097a09a484586730ce239ec6da96690fca387cab892f51bd512f61c98063013602a496780791c921a4c1a3833b0972179c13486730ce20e7c73d826f1c02090c2ec8b3516fa2f7c1848b5289730e4c0548063063a0c6ca50830305fa30041cfc68f0d0219c438e42698136018c3388e5682031a3c340831d06360f9c1f281690e35026e0318673013609a40808e3e84d30a9c0314101868a1a3c03187330152026c17e94a1060e0c243448e490c524b3c0808da91afe39740178269056e5ca470d42698c6a1a4c34085cd1bfa16ec121839f17a619845ec410180c6026c17e80a9016e010c19d86810dae0c1c18486891c9218a431a92cf0d2612542ec81010b9a2ee425293210fd620e433185d904d216ec55f8d4d0d9e364a134ce050d9e3312080c0630546026e03180a9259e026c31a86930d02172c19d868100c61b5c0548689259e0d1c18d967d04de092c0808e7d164e3812125cc2b16fe2fe461885ed282d040603180a9259e0d1c19d831b2cfa09bc1a2868f0e6604046178bfd17024054a0b410180c602a4967834706760c6cb3e826f0d021b5c3448e490c5218d439487390e7e04046bc824b177212945ac424b863a0c6c83e8db11ce600cc5fb91e3192e16842ce852482030cec34086d70d1e2dec6168c1f1ce6167438d40a99c92018c349868f0d020d1419d80a90ce619c434487330dae040495885cd009239343028c29185e30ac330874117de0c0c601410180c619c472280630d0219c43478101054a1c72080c0630ce609a405486710d021a4c2e686050d121144726830706120cec36b83450d1e1ccc1a384b9020212942f182a51c410406ba7824b020112e603186710ce61a0434982690b9a0c1c184868906761b5c1a2868f0e6612e4a7e8bb9094a31c41258e4c89730c7418d8e7d0e02181425e439f86761a0436b8b87189a318c6328c610e8217bc73e434b908e4842190c301050509a615180628153018c338804901523924314826900c60c7c18e8d791b46370c726802f24221274022876923e2445c38080ad1c2a0b3415b828284d3018c338804900c619cc19d86890d021b5c33886930b9a28f471f40a980c619cc04dc0630d261a3c3408347068a0cec3448d791c7e19c457d85cb1c8a1ccc36b8e4d04de37dc5938bb904860c2415e84a50e3a079a03cc6711b1d018e03c809b0cda1a24031845130ca129413494a080f30cec04d866d0d021b5c3448e09068e0c74054945329926104135864b0c9e28dc5dc8a870d021a541a484a500f25d6a054c33b068a026c19084390cda1a0436b868f0e66382403180a900a64794a6498410c9e0d2a054c33b068a026c19084390cda1a0436b868f0e661a24704834704e202a425c84e5094a0e7c396833b0d021b5c6f48e7d083e45aa272ce09013619b419d834704e202a425c86810dae1394301864b16e9180e3498347068a0cec1a485e31caa36249c98db089cb532c04d4321813619b419d86810dae018c1a3831d0642139413894530d261a041a385d10bc638fa272c48909520d1c19d921730a60744ae1432180c6026c336833b0d021b5c2448693068e0d1418f869506360c84252920509ca485c02994bf30a609ac73c94cb299261043278433099e180c8f28a6f00fe22142a581c91aa622a445988a5116a309c45546038d021a54267834900f20ed2272c09b0cda11a21cfd855013502a605496c684d30cec1a3809b0cda09c434086d7068a1a3c3998e09063a0b34a6594532992610425c864f0866079c6dc8e7d229a364a0f3d16b25521cf43a387491a8d026e031868f068a1a541a481e71cfe0e7c04d87331d0609a427281952cb616842708c6c89cb395c34a83491cea139422dc72909ae29ea134c05f2a9e528423094c11cea0b3492798652a7e375428487291cd2175c26a858b1a39026e704809b03ce36d4031839f08b6363c73f8e7b04d2114c72b445ba42e52fc9e581791baa4c6473a4453805e5c2a1cfc1e7073e395c704809b1b6a0d141a48347067637ac0318e83083e470c3b887bb05ea0b3491793e91b1d0e7e704809b03ce36d41a28349068e0cec6f580632b5a00b4741841f012a1dc43b787bb0f3e0bd4166922f240e363c0bc8145244d09a604d81e71b6a382403186891cf611449338d8e83cf3824031839f03ce393419d834508721a3c3998693068e377c20f8a531406114c3b887bb2c660b3491797572942189c2f3826908b517ee26195f683cf079c726453fa45e119c07284a883cf018c1cf83450d1e1ccc70486810d2a079c25184a50b42168c38d98a32a7e14fc2fd8e6f1cc23604728872909ae48bca5f8c1d12ca147c95345fb8dfe) (q (ReplayFast.packedGroup 6 0x3f5c2d18151025e16142298fef1ff2407421695e703c2409c81487e902f22054b3c4453828a04e47eb94a50ce63fa2035cb83028a04e47eb8151025e2ebc5dc806b08a657ac2808f912ca23e5a280d4a50cda161480e4453971e400a035c035048a01ac3b188011f26168c07c858508a64004280805f175914067fa90130e321b3c2c7854f09861402229d5eb08a640825dccbaf006a04e496c875f1c3e55948024baf9706051409c8baf1fad2ec6159862f23c22dccbbe4baf80863e4c5d6d1f530e2168c39b8ba1a002401c6f69008973f19b42309498971f121c2d18ffd08c212a25c6d565223244da5c5c04b22aa124c2ec981e971359acb304b859a8e35243a38cc0970704e40a98ffe96ff122489941ab86820cf40d54b7d8c8e19442424b7b96f6302439c8c0696f71d0439e8c3896eb30f4605874718752dce2878ca096df112c2ec82611aad2d661b4837104412d4e24080290802100c1454b51961e196a5a6c2b101412cd61e38288964f2c3c162953096271ac42654b118bb224aa587c70f0e2a4912546c1ef05c25792545c23f006606d23bac77526712a1e37492188af315e4aad4247880a06aa113c22705da091a53dc41b051e0bd253ac505093251d2537c3cb2cc5292e314946094870a64a108827105e445c3b991370002559251ecb2b211d28ee02c8465010928de149908e9457423c514c293144b08fcad14a23af3e196a50dc62f0922121250cd521030614249a149f782c651e2428c29910a2413a4f1c633071203f24d8cdbb2d1a3792428c28d299218bc428829505221224817916f0b8a514c2e485c1059a41341bf90411bc655b41c48fd72b1249144b2904b090a4b4425f84bb209226c47ce905122a6276c75c802f2e165a2c82349db80a64be24d8c141279a060c3bb878f0229259628a84848dcb122433685c30dca196a452c4bb2b112146146862f10a2122432e4851851a0a4414a8851114a40c4820862f0df240d44d8924d12ca3f5a4d8c8a505220a3414a8851208240c481a94c91bb21c5437c862f05ce00d40a989651fae0e1c144802503e207bcb90840f01261dbc404923d20660674172496582a600d428385952aa522a64548b610e862d32454c7410e962d42452c28d052a2144820958b1fae514c1bf9049264646dc8c048518c5e5df48204847848a568a3fcc49b05a21ca433447dfb0e2069a3edc58f1a4d1f3615a95e4836b01140da47b5a8e620aa3d9d51102091cb614f92108e47011489f446fafba0b6c23746e58e1e1a5a356c5452bfd1a8e0e795de8a4f06ec293925d19e51a7e20793548d2b103cb5f43278d460eb419346898d565812302c6ad2759180e356836f066503c6078906e80e7544403945e3879e515a2e6d5432342196a2b1c6732ecd13960b5944e897b006409344b98c5e0ad4a47865a87f3163cc08439f80c6529471783211af21a0419d86950692134408384c901f226aa1b3c6f92aa50d961928ace86bf0304a02435d8c5212743fc43219c124d1c70483212cee3912190ce4900c61a4c34086350ba60c843028e3f0d1211446a585d91c4d0c863408e0900c6119c132836706c90c7e28394f285fb168425642838eda1e14134c0c12d11092e54889b114e9068e39497d482030b9414540a988ce5caa04dc487252101e60e980b480c701e47048063051a532404d806301520a4c6fb40a98152026c03c8063051a1a3c340834506760c7418d8e011b6a122c14790b7014605ac0b2871b08720f9a054c09b00c60a6414898431c01026e031828d2992018c04d82990091026e04d80a900c60a3418f831b0346183c08082228347018c146831f0636086c080c03f1b4502a603c8063051a0d1c19d82710495026e0f9809b00c60a3401e976f04be02a473d8299020236c204dc063051a532404d85e900f2018c14686930d020d1c19d81a31c1e0a7c6f8824b04e200f42e5969a8347026c2f4807900c60a341a3833b063e0c7414c82910346380204dc5e900f2018c146834706760c7c18e809b015204046cd81a3b0720a2412584812d3e09c2080c06300f20a341a3833b2b3e09c41258df68153610c031409b80c60a34a64804900f2018c1498e0880f3018c14686930d1e1a041a2833b063e0d2418e831b0ce619c434487330dae02a408081f30b9a068c1348db51b6e36e404d807905060a246cc830106060b6c2418bb907ce129438d984d06bd09a603186730ce202a408081a30d021a4c0f985cd06761b5c1a2868f0e661a24146831f063a0a7c741828306020c0c5dc84a52eba1cb454a85ed1519068e6d8829f1cf50406339867100c60a3418f831d020209a470041018ce21a3c34081010e36018c146867102020e7c03c867306761a0436b83450d1e1ccc18f8349063a0c6c647828306020c0c16d824b07ca36f40d18e051bae372c2a3817b2eba278a080c6710ce6018c146831f063a0404134c32104971a4c340831b0b960872080c0a900c60a3418f831d0636026c1f38303050502a657d8df7015219c43398063051a1a3c340831f063a0c6c14e81011c420a0ca69830330cd04063398063051a2bec05486050ce21a0434985cd068e0cecacf826f0dae0d1434787330d120c6c5dc84a50202090c0fa8d93192a322c39f8c908203018c054829d0ce60a3457d86050ce21a0434985cd068e) (ReplayFast.packedGroup 6 0x11e44414c2b82a221ba604c341238113f6a1e84fc97f719fcbf648a58c5e0e1c15992090511210e0ad8189220d1c361c382b329711bae2e28f688ca31234346870d269d191e2c894ec843308643288649095915b686c84b7afee434210cc6490d5e194c3288647108615b4a6488a50d8e085400e84850dd21c7cac4851b0b4a591c25b806b043112de10a86af1086194400e86e90e3e194c324856d0b4a591c10c88430ca2007437486530ada191c2e285c1299222942ef85a522a2121436395890a3612dc37585030b0e00f401686f92a6a554cac290c91ffe3b7c8888fb6914b229401e801d002e17143238651090a1bac22f84688adb229401e801d002e171432386510ca65324616848508d215b422f4bc59812051c5fd48a5978a08542e286470ca2192445295a52f792f166178843007e007401685c50c8e194437c8bc5186230cc6d88db3185530ce2c385a1090a5a0c28195529863210c2e290ca978b30bc421803d007e00b42e286f91dc630c473190f3178a57ac8744bc5802e191c3288bc52c8530c62c38f6921a614140a99552985f19242574c2d8d8e007432386511857121437485152b112f1637584589637145cac448a58b821714a5691709087210c00e86470ca2192435684a69087194c32886470b8a00f438c801b2f3a144cbcf4219807a00fc2e28f691d223d3c3248245042a191c329884304322e5c2e286af099a2f140688b1b079e594a375c6c90dd622921d7c3af19e130a614c8ad305a200048a54c2785961224b3a4c21892a4c7a3edc3770fb5307e37386a70e3930761ea836906065b92607c39f1bbd302e0f582ab2b2530268218bfb02aa3cba603c6a90b95300e35a916697fb23e43a388f68f97096c01e80870f960db410d4bfb97f605140a48f5e97f7410c7944bf98a3262122fec5fd04c12fde25b84ca880b101420180b897df03bcbe34be986ee577a5f1c3772a2261240834be1823a102c2f1430586e20c142194bdf8d52440a5eec50d0aa12f66674873297af1a940fc8bfa97a701ac79581311e2d2ee61ba86d88b8f171c5ac4bad86d20f442194b89857a567a5bdc0372a352dd6a1b927c96e74334a8c9078842308448b74a338832052c5194831818220c25b8cb7b16e92bde23d84a893c3141c0a1829d2df214ba29fc47f0a7d1f6e11686948e570b1432b46d193c656220e7cd3f1a821d1c65d406b82a601ac09c8ffe81cb12bc25480e5245d01ae09c806b039e3aa2366c5d91a45153e88b86290f8e003489b41cf828a04e47eb8527028a04e47eb81cf025e153c36886cd2c3e3e4c91782cd1ffa400c80080ff81fe4f4a368c12f027205147eb81cf0d9a153cb0f84870b46054424e86291fe63ff48019001237244e42ec958309ae1fac3f48fe90a0620e440092030a9a198c07984c30ab213f2366c4870b4614348e592b50d62133c5d4868d0afe15f40cb87328a9f04e480341cf828a04e47eb8151025e073c36686d1200a587c2d1854f0e32573c7fc8ff51ff642ec3679139211e19c4bc78d3f0b1e42ca2a7c5a3090e587c8e5973b0a9e143c288913b09ba57cc39890070fb61cac7f890292272404a3edd00b203a44e47f6472b8b1e1ca46a38d290d9e135c80646d18d9a051409c8fd70b4601ac09797bb1d5a3abc38c96512e765c1475585111d6657cc3988eb10b1e2dc2366c48700d6051409c8fd7025e149c6b597bb1ada3abc38c866d2e7611fc241853f96e61952293c4870b46140623384a8839f01ac0a281391fae073c2d18501294a14fc3368eae8a033a747cd81e788ce526a0e7c151027205147eb806b1772121c2d18091025e073c222844b2c3e35ac7568d6d1d5e3a745d6850117121c64b2894a50952017c42794a12a523a94b9d970530e2063c1208511008257cc3988eb313c2079c21597a2839f04e47fe81392006054409c81451fae01ac5dc8f93028a04e47eb806b02a252940e7804889f71b3c27d41cf8b46161409787192e765c1428785112be613743988239039e40843ed902a847317948c28239016d073e2ec85271d66408c0e792168a4f1b3c6ad8d5d0e7634e20e7c5d909ae34bc6958d231a5a1cec39586cd0da213e42938af7039e32d25dccea71f2242dcb0f9613245e485c9e58ff51ff246148be942321663fecb3990ba975f1764c0e9668974318bc159884297131c6468384832e7501ae5c1814502723f5c097815100d6168c07c803517122e847fe95eb261e4004b97875c88af1b2436384569743121c2d18ff313c60aac5d7973b2c86153438b8ba9291246845d04baf890614348b79001059a126c8e74b899706054409c81451fae01ac24385a3006a2ebc3178bb92c86143c7f9871905662e24b824bb981f24c3c3ae8ffd2bd65e6c8004baf827201ac02280f9200a3f84229c29f254101ae0358b83028a04e47eb8151025e114c5d78f930b0a2ee4af58dd289ff1b3c2c784fe9773168c89d8bb9216e3fec55f92f51fbd2ee6032842d24065c8c08383772e652ebe7c98bad8bd2168ca5285011fce3fac02f884f29422e3cb9d854f0a1e133c2bc867d2cdd2e3e38c86748a03168c2c285e9260e3fd480890132016480c21686cf0b1e1ca48ab81e11a8e064c39b44539706121c0a281391fae168c0358453294a12a4801867308c23faa229c13900d63e4c5c181450272)))) (q (q (ReplayFast.packedGroup 6 0x30be240802911f75b9462684328da306dc24084790da2310c32d8c4116a6083447cc2b308651b463688c4891ef008c05b46d18752083484c8e3f1c8606dc2238c2f11ee3144627841b0da242d247bc20d075243746179099036e5b9c136922f2ba63eec16888f911f61ce447b4c5187523144c50917098a338fc72184470da1313e0db893312621ce48cf892e985f083462883a921ba42646278481005230ba628c69d2dce1bcca294c4f8046313c16880b71f75313e0db919f11e531261d4820d213238fc72181b711b2312462388c90dae106c35488852169312e240802905660a12624cb53189606dc62788db0e665b7433d85a10dae3122627c1b70e72467c46b4c4d88020a2a625c3a9041a42640db904d083e232421b843913be584261dc0a11621221e19f916287530ea42f488870bbf112422285de9297236439e88da91cf15cc26e43a9875217a424084792b4a0ea44738986926b0de462148e78d9e06da44dc6c50dce4912193c359064d22162408479161e0acc32e43a9926a0ea444285eb111517be44d893a8753574c49a85e9041a00a400e83a90c9e239c2f685ef12f620fcaf982210bda252c49d897d08fe11e42528c4b12ce152c120852320f1239e2f4801d0046234c2f588cb11ae56dca6e43a9926a018c2f4820d00520074a98821f11ce30ec46985eb11ae1b0c41f9183161e231c1ba81fb11920ea48384c3b8bd217b42f7897b107e460c484837503ea24a4177906891cf239c2f688c4926b17a432589350cbe30ea624c8d70e8a2342596c5ef127d2c465968f5b1e9e0a3c79f4981927e250c39c8944926b173c324864b00c608340db84810052111c2228c49189631344c0893516220a441448389189e562483b85d92101313e2228e2b0bb2392a479cbfd11e53136625801d052a44345884c4b888a42742ec9092989323bc47688e30e8a12944724c47988a236261dcc3b10e12c462228f630bb23db24c0c445215e176485c465f889200a400e865f0d521742106c6710419226e2f5893e841b0b9c106889b1302111422485df036e0cec1a2839f181e38547138e3f1c9210d420e8b10930311e410682a92c9a260444d95d09303111422485df1c56390c72585d91301310e240847923061b5c35486549137083444d8e431c96111471586c70bb219c44c0489b841a226a4c2cc431309226e338889a988b23243a388d69887260c3a3892a919f248449f87471285226e15f82e709020074222964d2d02226c60797ff064235e47138e2f0476012ca1f8da3274a51fa106c1b70cde083446798411135233e2408479057e196c36186c5119e26344c387411259233e1e188ce9883262c4c38747125930fe4b5898b0e8a261a616c98d0e82261a593c9070e862442106cb272cee0832593c01d287e19bc240847926da369c6fd8e1905360aa447548cf890200a41548288841b19bc154820c9107263439e898a90ff5a5429744f982823fca106c48108f200a422388ce836f083459381b71106414c9f48ee8836f06dc43d84a5111106de27c8029003a008c01381b689f311e42548467185a111c222888b09f213b4436953d10fd30f65f88f86987717bc4454c39a3621952618c02f239d30be20387330de60a2a5a8c2d119bd2c9e22290c692bf1acc110420d841a3dba4adc3cf0511251e59a821a926f0344491420d803a008c49b954d2b3e251c84f8afb287e0af489390830216438c85d90df064a16ec484935d041a01fa4a3c9372b3e5534441905305ce56d443c84192aea42ea49bcee91106414c07a810310d924d600e872e920b11e400e80a107ae027a467c6590cb64bb48d8489b890211e415f8b508ca311fc33d8650912f562410f4895899221f2368c6d1164d224612281b4910730bc4a38883005200742228891126a225c23493b122ba184448188cd044224dc4a54891888a220c7748c2f112a11a446780f90052007444c84f3113e4ec48ae86111122088444789371135233e4418445185e225423484472a7a233c27384e912da1854b8e48cf805200744ac84f312be4ec48ae8611120a0884467895b126f07e484148959272139c27a8937084e2252617c5a1088e111426e90c72d96436256bc16529c9251e2618883088a251c7b784cd185e04bc0ae90c71dd24024025802f018203e4a1d4947803a484c26648839106168c2668447088a220c2d084dd0b46431c86890d909ae13244a34883910611e4254846715ae30b47b7889725c2133244bc949112e2542616c01d004656e244bc447088a13e427688972a7a251a615c6af0b952b5e261888308fe3dbca538ad69107220c86884c91106133443e4883910604bc23f84790b4652940b48c2b0a961be485d806308fe11e472793c1006a438c15091e30c524392615c88302ba168c23f84470046111461581c92a7a02d42bf90c720123f0461990d89857220c22384cf0cf605a4a52806302ba168c097801d0046542c03f8c2b03c605e422384cf0d7233bc85d8445218e30c46168fc098674f1ca1391b8986311148638447004647d4c38818f09ba4364b6184d721060c944824c2d806a014424b93f09857120401498a10515220e6158c2f110530ae4378c2b2176009c0359615185e111c22284dd02a643dc8758c2d2dd930be23f8447099a133c358973a985b130c868888388fe) (q (ReplayFast.packedGroup 6 0x7d47718b57094a0212197c48100520acc14441f583ea0cbc4bb873912e10cbe39f8745132d07d64c889950e7625b203cc02300f1076e3368397090211e40fa86550b862ee4240847903ea19542e185c50cb60e5c10681b7088e30fc1c581db065e46c41a788f8865f134419741db872e0edc11d820d003a008c1a286590872076c03f44d1890211e432d83bf07ae06dc61f847f088e1bdc203843903b619442688987113a13dc4a7438b890211e432d8397041a0d0c19d9245065e0f5c164842b07162f4c458432f836e30fc23f8479003a009c21b91bf03a6049c04f86511aa622c20fac3b70476083423c801d0c3a192c0fa834306762c3c61d88ea83eb0e5c197824d076e0834475890b05d207d447a8df71bf62c3cb72461d872e0834240802907b218741ba88fa8c3b08341cb83d9110e0edc11d86530892111430e4397872e21e2325c029003a581a1d0c449088a440219bc10f1fe5093610683a9213212041d084790c9621b2124c24d066e0922325c3a1041a0e5c1db864b129624a411d8029003a087c47081f720d121f646f81f503ee2422325c20d1c123834587908f08f2112424092c1074230bc014801d06d22d644639068874308347068e09075242642408029088e46c41d0865325d90e8610683a92132170c1cb81b709021124014844707720e8443e860b0c962d4c4c0487d836e0e5c1d4820d21320ee449e83a1841a0ea484c84470b8606dc240847f08f2112401386110c1a196c4c3898b0e722634203917b175a246448583a1211e0b241eb8f4f116204ac03543b99242183c3088c40872f0ea410681b7082a0e5c1dc909910fa184e307861290fb08341dc83a921320e5c240847910db19b432a460f8c1a182c46743b987720e5c20a81b7090211e430786550c273104308893c8c1f0e5c1dc83b710da182ca988615036e106c10693b104760074011860f01060acc309486d836e23a444643b9836e107c1db82ed072e10541d4904d077221b447984110e6e168443bc8ab13221d2c4b8486d907e455c43b95f310fa033c43643b9875206dc20d90b5076e0bbc1cb888311ba21c441f83b90e7a2444af9915712aa033c45143b991de243c32582c5282e25f21cbc3a9041a06dc1cb8e431c7e4264587841b21690e5e1db820d036e223c1dc831b0d66225446692450dce1bb448182ef211e0e5c48d8741123d240e46e88ed0c9e261a46ec74111ba23c2466ce0d0836386244ac4810052132e1ef8d8c87730ee446687190e2a111c2658894919b1c647178e33161d0ee610681b7090211e422483b9119a386496084cd164221f2466c3b70476183c10681b7090211e4224841b1c1a41a496088c7a12a1334463488f876e08ec10681b7090211e422484470d861a9c89793b10db60cec3078b0f2582132c447841b212a41a4463c4c9064a240a447c6a7088e132c11d801d0046184c59080850c2a253a32ccba31c11184e8478ed7047e41c2307c029003a171411043b99c12106c70a43b78c1e0edc35386c3090211e42248447225e4ec436d833b06f2223c96088c7099623321dbc60f0c26527c0db83b7077230b432c894511ae186449f49458e82236c30c89448cb3120423c865911ba261a616c3b90c1e06dc3248c2d0c1e194c1db85c309021124014844716a745ec14443b987720edc464892d12c31864490494b8c9e24b2368c379225d183e1dc83b7036e1b443078935988218644674871932a1cf44c846d187720edc0db8c4711aa185446546138772184c464848100520a141458c4b0da2193c46a46d1836e1b444a54613876e120422480292eae0a2c62588710d86185c309860f27361bb4bcc487198961204014828b050a0ee40db88710da224bc4998ca5125921c62408029050a06dc43888dd132a261c39e864f132123763a38741132e193c4c6487198961204014828b0da3536c8824413882645ca32fc1b7126224bc39c874512663d64493460f890211e430b86130ca915ce2b9908f083e41022b9c41b083a40da1dcc20d090200a4438837111f60edc43883b90566120423c865b0c1e54c21dcc87106e20834240802916a610cc1e183d905110ede36883b70ae6197c20a83b88cbf06dc620893511a915ce1db86d10752083484c8e3f1c8606dc58790b508360ee646a837112590ede1d4820d213238fc72181b711ba0edc587864f0c9242d4627841b11c10ede46e83b92a620edc2e7865e876f06dc1d486d1111a54c42248447188e0dac474892f11fe238439c8745076e24cc49390b507ce461c8bd85730d6a3122474c74711150ee646e86d106821114474837906d60ddc1dc8991121e2284067895309e246d44b043b98da223744748379036e0ee4455892f0e8a249a455c7470e9225b21dcc1b711ba1b4432588e906f20dac1d4820d2132310c224844708361c0c49788ff21961ce41dc83a1126622ac48985430d7645ea621c3a9056642d2474c6d1036e311c41f837b118e223caf988cd819e233246ec6d106e221c2368c5df0752083484c8e3f1c8606dc3688b0f216a106c621864f0c92313c46288e111d2628489190dd11ba19844784c4f875238fc7218b0f216a11e422484812582083484c8029003a0a3c83e822328a61bb48c54c43836e0ea410690991c7e390c58790b50836310c4964c49924613a44924c43841a) (ReplayFast.packedGroup 6 0x109c4ac45a9883642621dbc3b712ee1d044b643b78e961d0c4ca438391a21d2c46b424987ba008c4378085036e09242a386a7076e10f460f85a9070623443a188da8b531b4446a44b1931a1d0c4b5443d8d86008c22484470e220cec89743b784921a9c43780230a8e0e842da83dd010a06dc1db868f1bee1c741f1887c876f1a9c3618449088e1c449228c1f0dda2c9c0fc9071072a245c3a1891e84930e84124890f12860edc8ae88d8876f008c0fc83b720fa18544c543b788fe11e42f495f3131612942a5424987420f74011886f010a06dc23f84790e92170c1db80490c6e1c0421e854b120e09242f495f2887b129443d42498d4210f422281f920ee41c4193816902c605ac3e1902f1fc25f7c79f881d0f62107c04780c1013216f412487690b521d4a1dbc6a10e921114441890b12d60edc18b83ad03f2150c4ae907f1bf241dc8388327129e12c437d816902d61efc3e1875b205e3cfc3d885b7083e4fa412445c38c420f740db87492ba6234425288ca87430f74011886f010a06dc2e184490a8e0e84b8383d592ce1d2c4bd43a18892111c36183d512ce1d0c4bc83a112fd170e1ee81b70b8625f43a4897912ce129449d45c3836e021408580790c2515de208952287bb01e443c43b98b8e457a1d4d3b10441008e4378023090201e41d485c312610ea603c8085036e0ea41dc810b12522dcc37f804912590ee60db80850752187459e807907720f544948577119207e40fb83dc8aef186c49043b9836e02141d4861d167a1be403c8c4112c201e40db80850df231040248c450aee0ee449445778c6e07e41eec8e107ba23fa1d4c1b7010a2cf437c8079005200741d48c410aee25841dc87dc8aef06dc04286f900f2310402486ff0aee432c2ef892b0bb2433a1d4c1b7010a2cf422483a90b8e301c0db808507522cf4014801d2ba61f722e3c029003a182c30b87dc875301e4496402390de06dc04285c7167a0ea41ee83cb0c960aac011464b91d206da011c1b7010a18741ea802312f2242c0fc86218ba6235230ed07f0dfe41e22e9d15d127915de22290c30dfe42f21dbc447088a239a011c08507aa06dc02486ff20f20edc0118b730c2a24040fc88ca8047234c01186151275008e00e80232196455c121807f1dbd0ede240830706f2185c13596e72f0d0ea604284810052174c2bb861d06f20ea430b96e705090ea61ea88eb12f20edc31b83a91215187604283d50c3a235447589790c6e07dc83f461d810a0f540db80490dfe41e430e83b70c6e21f4469461da0f202141ea88c5276221f22e9c1b7010a2cf42408029003a251c0db8085167a1204014801d0aee173c59a82228aef06dc3a386f9090200a42bb88708b8f1204446886f0b87021439083e30052256a2bbc285090200a434e86f3051113460118f5901690f5622486a90ba50ede2408029166a28721d4c04920fe07ec47543a180c61c4460f43978d56133a1b0c6b1099d01e603c8888849f00a400e86af12bd09361ea9144841b11e400e809e83eb2274065890a81fb40dc0988fe880f301e40fa807908fe009c127843706c201e41cb89df06e20d0c1d08085041a0934127843700c606dc014801d01fa56a447683a911de1d1439c88e511e21a742528bdb0c410ea6224844707b61c4442b88a6872f01e4127843708fe009c1d48361ab6a0efc0958396849b01e4240802906ea277c12683090509093603c837513be12040148c4d087107d623c801d120a0284080c309086d01e61068479003a01e430a8101061207d4482809f237e12a20fac10100f20dd41848c2f08fe0f5c1ec973b004e0efc095836082031204014824d010a083403c8615020200a41ba84812dca0a12080c1f5085a03f44714079810a083408081f500f210b443980fd890200a400e832f01fa0ef48d3821a80f304040fa8085036e0edc47b80790606100cc5096e506d2596419788ed09a223921dbc101090200a412683b689a31cfc3a288f122e623ba1dbc8872c6204041d4c4812c0507d623c801d014104061068085003a0c241d4888702021c842d181f52c62484c2408029003a0b2c145840123a6171c21941f58e420c2423c801d11ee484c25498a1183a1834aa2410186120ea4443848108fe11e4014801d004e04040e981d900f2049c04f9631051610041db41018612221c0db84810052008c0fa84070e665b7437991f502010ea623f802707ae0efc1ec812b084a06dc23f801d15ae5cec1d483b788fe5cec0db85a10e6e076c45a88b30e7222da1d4c1db116a22cc3a288ae872f2f4c437438b8aee461a1b0c1db10dd0cbe1b09896841b2224106824f86121204014824d86060a12106c0850cea22220edcb83049d02160ed824d07524374042820d1f760b4443a420d91ee02160ed8397049a0edc11d83a9041a00740118085065e514cb72919b06e601fc7714085810a0ea40ed8e3f1c860e5c10684810052008c13b838b161e5e7ca608436871709dc0428397041a06dc24084790046196ca988bdf071610dc03c94c1220a07d21c5c48108f209dc32d83972a622f7c1d481db049a0edc11d81b7003a0ef41c4923b0d3a466c0fa8ee300f21294a754085872e100c1d481db1c7e390c12683b7047608340db848108f2007401182e5067e221c58782b3065e221432d83bd07122f7c91d869d2336))) (q (ReplayFast.packedGroup 6 0xdcc35140e181c230921ccc48725690e5e25d85788717101c8b9438380364e32055c02f01550d861599782866f00d49c0432785361e9a127d85b24bd092601a9728845f00d4b87422788fa340a106c623259507e615192fe83eb0a84b9641b78066494a087c43f2dbd0336147950c814b060c7eb407988020da41de8432805315d40d3402786d210041de843480471854af9401d804604bc0148079014a00741068027099a0332013c1b7003a0f7401180a50e7a243c01380cb1141009e014801d014a243c011868903e9007611380290d4e1b0c011812f08fe11e4224801d088e009cbb4809f0676491438886ed025602160358f5b02763c5a03cc0a500f207e408788ff126200a4011812f010a06dc2248447041a2cf41f4917b0d5624da0fcc029004604bc042847f08f21a9c373889b0e360cecbb4410f8052008c097808508fe11e408786890aa608bc0fc8049219a14a44a7422f80460294014810f0d12243c0fac0d112a5043e0878023025e00a4052820d010a07e402481f4841b11fc23c8447072e154a0fcc1b70dfe008c1d980a5025e01e404292bb049e0fbc42b9049057a107c8bb410f8046029445080cb121d02969d8802980f206dc01481f9125e24c439c8933081a008c097807903f206dc0148931125e1d144938739126608bc0428c4100921bfc38080a50cbe22ea052c913025e11fc23c8447021e3fcc7ff80a507d107e6011812f08f2007404f81b70052083420681f90052008c097807907d209220fcc023025e06dc0148877041a08bc0fc4249804604bc0db802910ee08341178f59064e1d1c48d824911810c9e48e8249118508be23f802702560e2c093420d90e21d1c3a0899683f304bc23f8479088e076c052c7f30aa500a6011812f010a06dc23f8027005207e418d86b3042204ac44d80a50e820edc10681db045e150445184f712a90836097820c814b0c6c359889b004604bc03c8085036e11e400e89330e7e249c19380a507be1c848e88541112613dc491432780f206dc18d86b3113624cc39f8927004e008c097847f010a08440958447088a076c5e9822f0a82167c449892309ba13ac49241f980f207e447f8327099a248c27b84e91126109c4924327836e01e40118337064e24cc39f89270a8224da19bc06312590c9e37386c5248a1ac449b41f9836e111c3a0836103f2089a127c023025e11fc013824f025658548c34227810a1c84011812f08f2007411380850e42008c097847f004e52c2127c12f08f20074113d56103b507e6011812f08fe11e42a681f9025e11fc01380cd2212049c8828227049223f4068891484930e6419b42279172034445e41f988fe11e4097854d0892111c0138717019a1b14884917b0e22049c0318dcd117e043c48c40cd92aa03444884029804601e40db892f044e00a42a0895103f206dc0118079125e089c2a08951025e021423f8027042204ac11780cd113d08be359831b025e11e4224844706da474419987112862373c09c8da684231acc37683c90e3900a62238b13010a1c840118481005208bc376821107be0a22117c951010a008c38d86b303f1089e1db896d0d8a1b9c2e18063248a1ac4359821192a207e6068890c804701e40db848108f21124014844710de008c1ee81f90706092410882270a8e15241db86c50dce08bc4b685c300c6527c3889245049e09641d4422f836e01e4437802307ba07e41c182490422089c2a383b70dce1b143a5896b00c6491412786191271089e014801d188224d43078220842309241c181f903e60f7403c8085036e1204224822f0b9619ec3578c4110ee0e84486899110e20d6419385df0d3a1f0c4c28bfd0f62089c1088c46844f089c2528b2c874302140db822f0892172c35785c6845f09241c181f907ba008c4378079036e1124014801d088a0884111822f07421d1c1dc8c4110ee26144be83070bd642642d1841f20990ee63a58449088a08bc2a383e307aa25ac4b483070bd616a485a43a1849207e4014801d044608841c183dd004621bc0db848108f20e842a3854907c60edc4b686e70b861a7418383a98ae6520c95b43a1889211140fc801d049200a4110822f0706260c4bd85a7121a1a940f983dd00f206dc620887713220c9c3e184a5103a17bc2de424987ba09241c1c1f9010a00a400e83b907060ea422486a90c16172a1c1c38307ba008c4378085036e0e842a38c1f09610e861dc81f900f202140db84490052007421e83a1044110f61c186048773574c2e94383870606dc437843d03f201e40428449005200743ee83a18d52184c2e5438383f221bc1dc85d283f307e430181f907ba0926011886f010a06dc4458747111a06dc2a383e10d66212c1db41f987ba008c4378079010a06dc2248447074216d41248383188221dc02485430d76186c4c8890d10e218dc380917b11da134430e907103f215dc623461d888a05a40b1816b2fbe15dc62281f920ee40bc7f08f3f27e63e922bbc481005215da30dc383036e171e1ee8747111915de183857705150e0e12483dd004621bc0db8547070625ac2e1c74b130d0e0e0db83dd049221bc0118547076e1b142a483a1010a112422380630e22170c3a5890d0b8e07e40fd838311da0c1c16581670ae5171e1db847920e210741ca902f1236520c88245c3929225b427b84e91132) (q (ReplayFast.packedGroup 6 0x2c21e4c15b0791249ea9088ddab7e53521e4c8dd079123ee47e88fa924b454410348fda34223f21dcc3b9124a1d2c3a18d60924b0ee4666873f1991248e0ad97a691bf2d6c46f8b32924318bc157865a923f02ac908473999f233f439c8cfa923b101ca91491b8e6e1cc419e867b0dad11fe173847e8aef14342bb4909892a2eba46dc13310d11a5e18e86968e1b4544484461bb0ba236a1b1c4830c350d1e3a0836285bb0d1c16e45c18c661c32080c3d9020107b62e081ec8dcb16fc3724919891a4b022a7c08d0a9d245e03193c0922b0a54519488f911e4a4a00ed84100390d76046835c8973123c25c42dd86a20b72489d54f240924460eb8086835b03b40d6425da76244bc12e821c8f9700f404187cb25c91bd65098a150e72285a34bc6f5097e1a5a487c369043923be4778a60921b126c9a240a5814a3ee4825817b200102960528f9d02fa3e4a485d7f721a5145628a8b1a921320fc8af821c8e131c244fd4907a52e5d74c3a874b153d241659885c2920755b40b743b1952e2a6c39c8a98874b0e941d88a3890db29344368a98920300f412d836d00fd23fe4e189cf0e82274a47eca4d152e1d0454d48fb95322a5c3a38a4c8e131c244fe447988f2572a47cd86900551c264f4870913d5170eb2485c330ee293a47bc9fd147e27ea47ad2a91aa22f32479cb4f167e2d8c5af48f19a9e29622d3c22b0b4d23be52f873914c523b65c28be51a8a1cf465e45a7a1765d74b24439b8b4e27e2115ca2f04560e6c1d68a2c91d74e7409343b99a8634fc3a08cba873b23ac60083b918fe0e7464d48eb882a31d460048e982a24e12473cfdd2a423e8a472c0f92a65238e0a085071a410d9e28183668fbf1f7c05a4327806e132419348e180124fc22e5c59701ee0d7a2afc33f0861154e0c095b2885306442af431185360a4484742bf857e10a41884327864a2dec19385cb0ed91376aee84dd0a1e154a296d46d0a591c36159870c91bf1d045ae48dd8a3a5e0246dc491056a222c0ac80a29117124444548d791ae138c59748d9b036036a46bc48d066a1ae43898552814b060405248d5af9201aa078c0f109c5070e20f85990385234e99b91b8822b060c08a4555883e166465d43bb829a1552191c323077508c69bf88d281930d4419f8057019208c2469d44d0a3e19fc2e848d1a7b64d62467c6890e3d233625f80c8824b007c09248cb899a0bfc4e348c98d9e297c1858a96918f0a848e148c585420a6484748c384ae47ba460d58b216122fe0a8806b23ae42da395c7190e5522f62879588910b141cb77430d85460c320f4c2af22e2514c0f493e490330064a9744c78c5a22120f6c62b03d9131626384c5103122ee25d84dc917318bc159924c916f46ac03548b58a221212459c179264d21e643c9424916303042394583a9d205e42c148afae4a01aa455c6270909229e0ab979091471fcc0f248a180125faa302c4912af512060ac860488ff11fc240489fa59e3eda44ec4c9138d226e01895e091331b9c8e54895a77e1d92310d43f00360b0431786213105224e76285bb1dc9223e1e78a6e8c0b006c302447380a211ca446c2b50c5e0e0c641488b856a18bc1c18a229113056492b488785260a3c85b48858a2e1212441cb3d21a11efe3df8ea890fb0e1c64b487b97e23d1243cd5010cb121ce289887290ef144c32c48758c5e0accbbe487382c60f222d9c5b325a121c63ad909f083a423a437c50d090921b639e8a9a90bb2fc47c0484b854a0e1cace481d89ae255a3f9c36906591f76075812c8f873e94967906884033ef4967909a801f003c10047bfa9763b5a3dcc5812cae15f23d9d14705a2516a3d8d0b90f4f1064b56475b88322efa3a9c08f28bd1c361c482888e031a2428f401d803a2ec237dc01d16f91bde00e8b748de700745ec46e9803a2f8a373c01d150d1ab600e86ac81db0074076469f803a1a7a039c01d00e503c600e80f08da300743d946c5803a286a35ec01d2a21115600e84548d77007464246ab803a5a7a352c01d283d1a8e00e91e48d1300743744231803a08c232fc01d286d196600e91e0890b0074242402b803a00aa329c6cf16dd0a1e1c282e3050d15ee2bd85a8861b07e418646518a325ebc90a464b8a1e1444ac496608c6f0b14aac4623ab2a5f42310d79f0cf61a2c9b9447395ea4e420ffc01308e65fec0ff461d881e46cc172461ba14e0a2208ad3510229184e120934c8c1f0074247957b0a1a4a9c917460b900e1e1406b46058c5e288a2f7c02f1e55177e0ab92d68ba7175c39484d51a39172e3c296ba8b8f1c1c4f045c38e7a1d0454e40dd8aae0604c4840d781ba000c06b45bd8a2658022d4c01d255e33a439a45a7951217c454b4579887e141497b4577803a121c2ce848524c2482c113454980d602622a1c769292d14a61c3815b2cca0a2a268c04b0a0a5192258c28522de4f12240c29720e111fe14e8a3686c71a641b143f5847630a21b1c3630d7a21741fa447986821ee2224c35b17ad111e1f1919c888b0a5c827443da16e21345728bea886b13840778580884f019423444078812514a200c6e307e60e6c1c043dd9eb61c1c7b2432780720c9a1eac48329110926150824881b30364a7543c98c5e1c32072c44712c9036606c80e487730ec45b443b789265c5a0fac03503e90ea624798888743) (ReplayFast.packedGroup 6 0xc26b0f921320ce059c2d194a5007e079415a802d042e09b47d590991d9e41a4024804501f216ec121806d17962b0427684f317922f0c25a85770ba90796a5285a302ce419c24394d328f64bbc18481e503c25c8c08391cd1132336206fc5a3090e0a8c38680df2c6a520c19486e681bf07ac15194a50b46587c24383911eb610b40b4920301be585c0f083ef22e6544c38b954717522bd21c8cf171ede369c1c9813b06fa3d9c2c78a3886fb121ca4884850c660a8c2d183d509b613642bb86f70722490c34e830306020b6416b971106ae07241be4391881a0e44b884c05882615f2600c6cf00d9288e7b58a231e092ff693f93d31e152fae7b1909328f6411a5f2cf670ce212349da82a91ede17f42e68d588bf34b84234924e861b230c186406d848616ec0368ce10bf106462ce84870a1a47fc2be8191236a138457a8be397f6504a5efd2490be73c147b4927f0bb21b3c3f587570be616d45fa87d897b713345b68a6697b30f1c48e821a97af277c19f9630979b5fdc83d4bbfafee43522a8c48f0a2615425dcd0b12c4e42ea5d8c7a512b92ebe01e81eb05c2302c34f400f81ee003a5d1c4c930112e160aa907d200600e45bec3250a0e030406d4b75aa0e33b25b7c445052640b22a8c1610aa12da686280511f7d2d8e7d283251f592d7e166830c96bb05ecb8a460b89920c9407b860a866719e4199430d84ae0c325adc17b28b91d567a88f5d05a24d7a262c4c50ea92d666c28ea31b0628ba2a7d1170a9d2d5e2898eac96a7475463d4b4f8a32121259fd60d09092cd6157862f091a21d432e87132c892cce443907e965b0b9c8cd826d13f12ca6122803103692c9e0ba89c4897b058428984bd28952c862eb8d1c917b0acc43a801d151a207a446c49111191b06a2991710cb210249d340bb817606f235fc8750cb2278c45e46698d7e1b0433440df82d210b406f4b1b85be52a2589c62f09092c3e012831095eb05a4b0e4ae5ab362dea3cbc0c10306044c3cb94d4865307ac151838d02ba248c2169577070e0d4c1944111b04a0442553c2430b052a7e15090b290f304cc98d466f8cde21e2544d3ef2c4248ea127c42d049d13f626b84fc950f1cb4aa0876c854b05ec7f2424f854a093a194c32907c91176364845c94f7566c035931a8b07030409d83251a1111de21f8507011618a423b8793021e20cc3f285d928ca1134331800909aa1c9c2c148eb9c3e1e3cabc947c9033056c21682a5070e23ac1f286b310310ca61c3815b2ada5bf419484832c1a595c095801f08bd206638d863310312866317979491d7056cb5345df8542177a45cd6b7283657d2305c1490c16601a382d1750e0a1bf4a0648a582f223aa425c13d143114a642584830a51103e83b8a4b218107c6220940c83df18a48f64025b0820acc31788b9070e0a2401281ef03e20b94b18834f067a103c452972108f61c54be7865c94df308c5948c05231a30d2064c3530191293e8e296d8947f0ecc04b40cd8b76033251dc7070ee21dbc416880930665af251cc183018253543cb9406946f0a5414c90b694670904a2e4819a96e4ee2070c0e110311ed638387b52d7928be0269310812b0a64026809486730a5c19282410b760ce246ec8dd279901363b8804d0ed128b614a92a4944f0a54a7f4a25a96a451a511c2d1041d28768ab93b122be4544a964a1b8c5208ba50ac4d72fb527a60a986ff265608bc3b784752e8d248e15581690a265bf41c389232ada093c31881d3044d23e62ca822f08ea53ca442c6a5219510ae8b88407880e571a212c42b084a0d5a22cc459152623e23a9c707087e141c3a987c70fca200c4424965a28e25943bb49e1831a265e0ad81e0932b14340c692dd01d615fa1d9c2d1052a1ddc3be88290f762e9c1d982f4932310fc49f4863806e218a4bec97d212d26367df90d727aa401a27cc4f9216204fc7ff44f982ae13e24c5c0c1027634024c3c7ed0efe54224c2d459012d260e26b97f29303496c9a9497f853e5fe24bed7f721291176363845c92f741dc7da8a25218925e60a890ae809b1eec41c9117009925de7da90af0f8a3ff24b8c29305323cfa3e2c7c50ed2540a4b6c0f7133525ae12f8a3a8fe3124c3f84969afee43324b3c7211531257e3bb80070fdd24fe49f91468a9f257c2a74965852a47624b0c0f901ee3afa4afc8590ac228d24aec2410b7631da4add423253d1d9eaf387ed0ece4afa3d3c7a7006a4e143cd4959848a4e84c3c48d191a209a244ac245112a49922efc1572b1e177a4abc48512ab583422f49538c5260ba481c90302ed2546134941b298d253e0a38aa69297475c03548a1997e176e3b4932a88cb434c2dd907a87ff11946534339ade2519c002422981ee26ca007c00f2fd5013614c862905a212745218c29226e21648a38a352852199411485db009a0ffc19c41fd914207f24a4c04b2c352216442942f0a61036e06d8947a83614c24a2d23f2625250e01a926e927f1dfc1ae493d9852290c11d972692771ca42c7891b9a865b748d0891b039d24e60358f7f027a3c8249bc5390cb124d6284817d2c4a1e62378d5430e621bc42424933953645f451346578a8e195a498d22910cd24be5bd914914f524b6376919887930acc31783c929e121e615488788407461c8be820292572dec8a188a6925312740c194d52b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x526c2c3898b05a22c5c7b98f792ace23743be8f190f7621cc3aa4b1785a244743be87790f761f9c9af91b9174242ca3fcc4670cda38246ce87f908a22b4e2ee8a5b8c5e1964a80939a8ff3026c7aa8bf11ea1089e26d8f4f15a60b4424e84672f56114422b85d70bba296c58b8f8d044e3e0cab394330ff1089e24e8db505a2121c2ce886f09b2089c3138665286a20ec78f87bd02c64d7c85b4b178c520a4c332883b0f7a58cc7b74a5b85a212747a386290cca296c41d87bd0efe4a3c51a95171e792b4e7a784db08ce421c4c58ad31eea22547c14ad39ec62a9e14982d129ee107c7b7498b9e8222547a244db89b63c122eac2410526175226dca291316136a10bd7ab08a2118c5498216931712747b197ab09aa58dc32c8f670a2616444c54a5b9e8e3c4c314943489b73da47a78f3f2fbe136c7b54a59890e19d4b1d44db84820b4414984da94533d3c89c8f688c831904782485d8b3a2f7217dc2fb21fd1156bd5845108c62a4c84384548c83121c03681af0c82119c3b3867304ca021cbd4861f841a0dec30f4641890e01b442e86410ce258ecbc78f730ce2121c3178a191ef21ab406e4641893a121c3208f632f5658ec231810b09521354843858723aa31ec514989514b1217603685f32f1e19c424382a9276a18bc50c871309620b3488e87790fce49fc42e4a299f025fcc78e498b9ece5fcc78b47618ce22e822f9cf6b0be63dba320c4871ec658ec7b48f5b1e7e3dacc4a86411edd003e14e800e8dcf1d843bc4445a5c6524c93f406d81be412403680df088a1b9c7db9233131628a452d4a9195163b7a52dcedf15164252514c4672506122c96f8c6f219242f402890951ffe28a4868498ba0d6262cad08ec69317122caa6846725be0594941898a94530b442c78928931741ac842907313163f8a373c06d01be111432b8edf12f619cc66a86e69063056497446e7a17a57ac86446578ce655342338265122212ba222cf6501bf01b406f8f2b088a20c22b9c59d07321b9c5ee44459f3a1184637897b091e15cc3788a5b14524c04222866d29360b1c9f185c50cad28a624786f1145219b40818eb920a6412c07c980094b7040c75b909f01f2606481d45738b3a526c81b8a29260211161688eb920a6410499c8573088a56c2514ca5b1d7228a48274a5bab423ad24bdc4610ce65362418cf2b12f620c47ce4a5787322f743588ba911e120c64c38a57210e5534acb812f1fae411c81b8831209522c6458904694af119c4c3d0372b423ae24bdcf2b0ce6582c4c3897b0aa319cc01d82650aa2449a4c3c6732c16119c4bd48b19162412a4bdd047209657ac75c47678ce658ea2a8c08700ab015c02a977504190e3e5b2917d16cd037e036852701be419c15a9067051a059c44c863310c207941c78e9f1f563e9411f8fb90ece25ea1c7c38f2b420e3c16881671132419ca7280190c66168c4c394790aa2520437683cd2431261e76e8ee11d5246e40c18986871f07940b386331132419ca7280190b460ac48478a3928f21544a40838f243128e684b8fe92a2a22c484940df81be01b2478cc050afd1bde37b8e88913318cc286960b0cda0e2c0c84895aa92451a3bac62905a20144a93914681bf149c1948f0501be3a4431987748f9b0b4431497408eeb3d8caf58f6681bf18cc286960b0cda06441c581691ec63d3c06f93d916a118ce230924e88273d545458f448717168cb9d8413071607822cfcf4f15163cfa194c67329490c1e2cf850d02ba061c0c681de81bf3dbc3198f4e80db037c0368f2f20b23e7c1948ebb0eea415482c8f9f16520c1c81c4775a2725d7c81c8afb20610ca682c83292aaa4152194d139168e40e2036c0df06523d94865806d060e3edc76f8b29212901b603687751dd63f0c59490a08eeb1dd489c82611d411dd61308ed08bf31b3c548432981be432c19483ef01be2d1c85e80df0bf244e47db45f981be4252194cf6501bf037c79585f90f9a3e8475e804506524b643ba903c8f9b17e479583291f3a40dc5948eb88e2f03e455345f9a09a3cacaaa9249206e411c89c8f9c861349845444217ac6e115206fc0df02ce2184970821720fa0c247dd845995163b8a184c5f92131085e2fc830902ce2184970826d20ce0a34909801b08b2211c122889501f20b343e6821688b33a7c76282d104820ad422c45f985ce0c2660783090bf118ce20d8f5a81bf037c31987171e1a3d5cad08e968e2f3c147a78b291d211bde2c788dc8c673da406f8f052c3e3d8c89c8f4e81bf18cc7b480df1e09098602595ec81bf0b9c60782610dee168c89d80de8def52942d1913b04e73a4479f8f6f00925f7c02280f9180109862d18469210e12bc52b826114b617647b9858f1ef10986130827317e623c2319cf692c3e0b9c2d186330ce25e3c5f58be5095d18ceb0f8f631ed62f7c7b745d585a200e426dcad305e6002c5d887b689731c3497e44818de2351a10bc03f042e2c9456083a916c64d745ca4459807e09b400c821711262e1c58b8277075251e476b813b1d510fbe245803b00b2118c96f8458860f0c1c82490cb00db2bec24590791f6e3b7c868803901f20114367806d219a4f84a1f867130ba0b042404307891600ecacf963b060e4a6a194c329072319c425c913a86532bec8298eb9209a3e74817904f0d9e011401880f900d9) (ReplayFast.packedGroup 6 0x121cb0f920301e600d47f09077018201ac93f87e50eaa1e0c9b08af48d73144c83e815d0b46121cb0f973b29061ae4358907f099e19c43d9c6910ba25dfa3bdd07d2c3e1ae483f963d0eab3f8483b8c3320f51ae683890770c3b231cbb1927e88070a8404c42a580da02c42a882a525de06bc08184030d7203ec3ee861c8d734bbc0d78103080652ec0d7810302c21ae43bd8ed68c3b52ec0b086b90f65100e201855fab4241a2201c0f702c23b0416894bb1d8206bc7618419028e2aa455296310806157a152c00f0aa206bc08182a50f9a1d543f681af02063b3c168816b01ee3aa40d7817b02622a8c30e8aa48eab1d5476247cd835e040c15287cd0faa1fb607d87310fbb00cc022823f27651f5676b80f71d9e04d475447cd81ee41a483881351fc10a9624786732c16534c15246218b22260a152c1af034a0a9c310964b025e0a943e680fb2856266c4cf90b302f60a7480f47cd835e03dc76b81a51dca029414e8ab4854b03dc762942b054a266a35cc48f066a1acc35c96ae8f67423c3bdc0f7129d154600781af18de119caa6959f2b2e1544843816b051a1164373c2d1035e1274052875b2b65116651c908e801f1b9c0074135883205ec09a84588e6353847f446e7807e54722fad09b041e424a22cc77b1469062e2c88868801f062c0078fbb08b209b47d28fab048206bc08180f7133911667dd803b2a9a567c22a816b051a3e947d58fb508b24e3459244598bb209042fa88210f4a2d8c002400f8316003c373907d08b24262373c26d0f661cc43e6913904821b9c0d78edd2c6e1b140818ee10a2603dc0c081a515651f362478ecf01f600ccaf090970c5e21ba3d9c7310f6617543738ee48f671cc4085826d1d9e426c12185bb13e91cc68348ec50dcf03ec8cd86e72671003e01d938d0076062caa6959f2b2e11540b5828d001e426486d90c10f6642d2007c49d0efe003c16885d5048244e4398400f8efe423c00787e524fe424a007d09b0f4a1e0c2dd800e8eff41a489c90768e632d6c80743918302559c9fd92e683170e440c58fbb24923e940858b2529a606bc0818e9f01f6090c560959516c62b420c5d24925de534c0d78103093a1cc408582a7225a00b40c5877f1df65384812477f9dc603ec4cf829d2169062e24e877f1dca03ec0c5856e8eff16ec506829d1dae03ec4d74755a9c23f82398c2a7225a592c01681611d8a03ec2b7817b1fc11bde28c8b12844f119cad740b19eca01b405882268973173425c46659d2a3a5c2e6870d25fa3a6a058c0b11e09173e2cd965c8b3f3d3c7b58f670f9a3dba058c0b10b9e3a44022859f222e4ce47a7465382f247fa2e7c6530162173c022859f222e4fd47b346538162173c022859d093a167c88b9315015a05e4166921d0546103492145cf81623a422cfc75d257a3a421dbc83f0b9e48ea1cec20706630e7485d40b19e0a0cc40588451007a25acbd583b72d46039c2eb8487035e167428682d1093a21bc313866510761dfc51a8179243a5b2437940b18662119c05883b70b3e3d8c44a8f668b3f0b4424381af0a1a167404d84850c4e167c7bc841f0b3632ac5eb8c548b3f0144a93911c876f02c47a74331816200f4198859f042e3c342438f070d4a3c2c5fe87e9102a0edc77f862f0c83144c242459f94b23c347838a231e050cc601e845501620cc22a9c631061d0cc65148f62861f07ac91d9621043d02c601e82572242104c198867105765e3c18a830f30424584b6e82cd0aa602c47838f0b1ab23c3a2a9c6eb276902c65ea80b11ee64bf47bc40b1893a014493f87ed0efe02c40c086531f0d0cc678283310827448412b803d08ce19cc893962b00ae187a198d121066200f450e8257007a06bc5fa82a3151248ec34585ad0e62359410880270b8630f47bc433184ae00f4243850d061101ce173832104ae00f415181eb151248ec18a830f0d0a0da4039840326750c261518308844f01b411386410aa60cc47808e87082619b4b20960b1e0e515478544139d0e03ec7808f03047e09b478687d513da3c1c5969637094a3c2c2c889f28663154c320859f01f60cc433696412c161f740198412866319042a9859f01f61d5437b80330662104eaf08412866309b42ce8a8b0662427c2cd89f28def58dc46e459f9d1e167c33696412c163a4c44a8e948b3f3a3c1688e9722723a4cb1b86591d2a144c37b8e9a8aa71904782859f093a3a647478e8d05260b442ea8e970ff211848438e9b1d2a107c2a947f99d322a9c74946419e0a262c320887b2c6e1fe446e498b8c82359c6b4866f10f658dc3388487035e03dc74b8e951d361b3c394898b2a76455c39b8d6090f719c42438e910d4a1f7401980fb093a06bcaf093eb1ee61d7488b87e3223a55a4330810305521734584475581f61a943ee80332bc23dcc3ea8f808c833c14243864110f61d543398ad3035e040c07d846113512b4e74a8e9b0e5206bc08180f713171bc458448dd81f6226c7a2487b8c821f7474887f981f600ccaf08f668fbb21ec7a046418c821d54339846101351d567488f3f01f6042c0d78f6b0eaa09cc7b44755aa1e040c5814641a0ea16742868f3f0c82214c7b146418eba4a3474844db881a1f72113c06d0c823c1426d8467044e19b404d87550efb5eac228845731462b4a3aac4db044e1fe4233866d0136)) (q (ReplayFast.packedGroup 6 0x51d48388797115a056c7f0477f8efe1e2e86d897f21a51dfe3bf84630f151dfe0a984c913ce43549e490c28ef71dfc2448671219643243bd90d08eff41e48668a4b2195136e266963d0b421dfc3d787b309b61a6e34d90e28f67420c26dc4c909b51ebe3bf85a12c7a13343d787b30f931c1402447b380921a6e34d90de8f5f41f484180490b2a1b3c37f84c91a265724688478ba73e3b8c34d8ee48eff58f483c90cd0c52546414f883d025e01acb60842d2f691df60a984c90efa1414bfc829f05363bf485b88190f2e3aba3becef70ece3be23bdc6cf0e524ed415491510b9a35823b3c29f13d11d5654b95c915311c16314829f045d194e5f98a7c8be703e4618456f8d9e479a269c6cf09a648e227ece951ee62afc7c143f7abce132407c858909f909ce13984892c7a19c406f82ff099a0fda2afc2a92b210fde7b38f6f05a71ca43788d1e84e7037c058827305a63da433983f708c2335cb958f6b0b0e133417f808d0c523d9c7b786ff129a29d21fbcf6b0ce6133417f808d0c523a442af83f70b2a1bfc4a68a751ecd157e33985a11ede136e2ca8d0e87ef3de4a228f8683ff10fc0ff435ba99a136c2c042d385fe13347b4867308ce336a139cf3f05a60bfc2668f6b0bd2042c2dd82731a290b4e2f482ff099a0b4c7b184632b8217a40858f6b0fb2345c7b742d38bd217ca0ffc6ff14e900ce3148033093a02342dd82430c7e07fc3e440bf81f2024c18c87690eda445c8e38785261a019c06a82d305aa0d6c05f87ae86bb18a4264849d04d2141c3c087850f160d749949327100e110c22083f70e0a14c22a7d32b0a4f1b3c9b143299d9e35dc6bd80951dc9093e525904e8417082c84d413f805e15ba06fc52101be121c194813f01f2157c3ee8a8721361a943179097222257ac7f495c5212504fe29080df0652093c09f8eb9006a3b1424385a31d9e149c772866d0a9e5d9476e454f8522451c3bb8e1f16f6026446a8ed68a4f55943b887691072445c24e88590a9e28d4393865316b10ca6127813f0652148406f8eb9008a40bc57290410ec22a1c827424f8a42037c09f824f08ce149c81786b90cda026c81b877d208e451c3bb8e1f16f62e8482046b9806a40dc8278de11bba025230fd0972f1a424a2eac06b1389114e6fc8df520d2025483f424f827e065e1328467090e19cc3b38087095e187c2d197a8827f148406f813f032e093c83e85d501f21f7424384530c5e1a9485595eb2222428cae28fee88a703e43ee804508a642b22eac0371d7a362c6c38ed30b460b4414880951df6175476c96512f923bd403590911d59175601b8d8b1b0e025477d82d1090e2dec3b491170c5e1a9488e8ef51dda53e45ab96428a93466c0da424f827e065c136852101be00d41278549008a03e459492d92f661d7c3ae8e1f222e17541218b7b211e1ae4081899c8d73168cb2897c915bd1756352865920da144c47345498a42037c09f8197049e152475c826d0b4617540b497c900d63b3c120829105662c322eaca3d06222dec3b887bb1d9e0b44c2b45499d823ad416885a30a925944be48ec900d653ec75245499d86289c20d8ecc849f1274127804501f24b64618875f059a387c01a921101260a34426812f116d093e01a849d049e292c76a82d104820a44a2e82f302f21edc45f9384849f3b047658d731ade02520cbc24f032e11548264197849e04fc0cb852101be1524022913f0ebe387c5bd84550ec241022a4c4551d71093e09f81970a42037c12785491d7a2a1c82f4549806e168c3aa8169085a480c0f080f302f25ecc771424f832e148406f824f209e510ca318eb8849f00dc2d1854902d210b4901972303c203cc083817906865ecc1278ee48a9311cc03589e709bb0124a52424f93ce093c0354197832e40bc22ac5a32275065e29080df006a3b14817907f0b4603e4bd9953302f25f840b49622827f148406f813f08aa065c826852101be127481b82d1048221442ea945d209e1a9432c85130149065e01b961f0b46065c84c829109ba43048a38e410eee0e3c70f97c90a91137614880372182451c85a88e90eed0e3e71e809521b5065e24385a3093a065c0b486b905a244e412082910baa517486181790e32594415984dd071e42fa35cc19702d2121c2d1820b21361c64c2f96512f9257cc84f86f100d623ca105c29f0b765084413820b2125065e01b8311032e0b4489c824112f24e220cbd08f032e424c8478151064a1a9451c90970a2605740c384d711ad065e0cb909a88ab41f43bf961f205d04fe35c813f0f6621cc3bd9443209a148406f904f053e508441387e324fe411c63d801908a91ece09f86b90a42037c3e687b3209a1234bc786712c76410414d8151006e412c9c390468f67057424685130b4619c4b9d94830e261ecc26747cd8a42037c239904d2082065c827447382ba144c2d184872e76520c3588bfb099d065e0a889e6827f1ae409f87610a42037c3ea84732c3e05a421690db2006168c243829f03c24f5486981912396065c8b94473ac3e11ca09fc6b90a42037c3e68fd7090e1f54bc786712c76410409f88b08fab41345e989e7209d1f362d1961f227611cc3aad0b521b607d486f447380d6279c02490052186582c060847321a91ae629080df205e1d5435c877b8b46121ca418cef049d1d5683e877b0b46) (q (ReplayFast.packedGroup 6 0x136c2a4854f891207ac31786a522e20abc26380e51c66247444b4549a1b644e486144db89b614ae7148e25145d136e21f893f0a061dd216bc0df05ae136c29085a10826427c2ca8bda89b7104c233924f21290b5e60780df06ba136c290803d099a0b5c5b685272132168484985d924fe1f9470f932b051a60846868595213d0b5e89082d689b7037c60784db0a53587c890909489b70b5c84a960b0d4a19d21aec0df06ba136cad08e9089b70b4405885210b42136c23384a900ea0bfc2668c5289b714ac6d1803d09b5032606482e489b70b9c6d38f630a52122431791710cbe039448e958927510d7606f84db1e9e02c40f582a32c7a16847b58e9106ba063428c838d0b02152423e840d1ac9152632f873286bb03e401886291b42369429082ff093a023478b81db0a0e093e127835c8853168433982fd241a11f415181eb26060b649e78d652d0e1034214835689b7037c26d852b87fe4484293c463137a5cac244867489b7303c06f84db08263d3a26dcf4f05af095cb1e85a1007a0a8c0f58bf515121a1434585ad06b60b5c9b4447b918a484212ac02f11210826344871a820f095410486bd020d1116151923b2e921f04bdb86d287c314142c485de85af230c605842d056e095c0f5973d0d3e0b5a1e4c62905424ab216bc25705ae0b64312911510aa10bc0f184a52b190c3610782cd06190d8626480f9049d0d6e0c6851906b50b4e0c68519071a618a127c70702aa14c440188070f8e1e1400880d481bf037c04481d101524124bfb904a83a3022406f81d10152093c81782d30cda12246f18ddf206e414c168862f0cbe24bc0728485208246c4159948485a70b9c6078de30415093e8179049209e0a7c314822f20a5082e24493b50c5e197c07291b083a3022406f80a9205e074410582d3209a412433884891d7246f40ab8141276a41041b08fd68417093c82641d181be0224054902f03a2082c169d04d165640da105d639209a411c82986cf2f2e11120e8d4432092413c14f9333284102a6795808981be022405481d10792082c1698bcd052247243b88769105a445c8a397f70a4e590485f42d3a0f200dc1688e2d1c620254866866d2192434439489328417074479f84db0162575c1688f671ede141439482d30e5202c42828da31b4e0b4424e8f63313a135c49485651e2e205c41c880f10b21d3c7b5820b1eb50b4ebd582d308a10f2606f8089015225f47a7420b8cda0f220e8c20b03a2082c1f0845308f62cac485447b979a114e8658b2b20f10f8605882d11e7e3d9c28285890a565eac22884d50bae34743948f6e84170f847a7909920d2425484b85890416114c84997ab09aa2434bfc8b0f1fd1114e2c4849d09ae11ec93f420ba12e41a44bf909a8153022406f85a1041602a4229854f0a91157e8d88b7e8a9f0b4424e854f0abe00dc14891c906961da41949117173e451c76e455f9d8a52d499c454f952241e2229c2d10b420cbe23384a900ea287a054c20b0112037c0548f4f1d9e41a484a8b6d01f252cc18c876d064a1e1484782692e4a3fa2054c0a908ce55f484f8f4f213642541978a1a8417022406f820b08a607462a481d105220b4424e8b2b06963b8a0e8c1d11d89152679f84db95163a42229c4db0b4200d42298291099a15248e48b2b0ed2390488b838f02a613248a384890c5e271c50390c1311a0acc0ba45499656432a229c03520fa44e4229907709125312295cf691ec63dbc120927f0bb215ba294ca231ed1136e16880b10b420bfc26684db091212a42318f691ec63dbc2ec85951a1a461462e44db899a0bfc1688f3f02163da45118f6b1ec6543c2318c5f00ea26f2105c08901be082c1f0cf4f212a0c469cf8ece841716847a79069212a082c24484a908c62db42669093213e16540a98b430a52342c1888c1321320acc26d431187c20c42294c5fd1a1a176484c43e183ee07ec5e08c8722be0f841e98d111a261d1c658420ba0d2082c23186752e55082e105909888f714143f488150aca1ca484f42d389aa2c82139c72917a108162838269283614aa0e8c02f0a91022606f827305a611ec10280890abe0742044c08903a31334bfb8ee11616054c26480f9217e271c4d581d719ad022633984672b2209940448ae3006a12bcb9a828d122207440938b8301321dc441697f90a4f603486a420588f60b4c8649079040a590485e84d70a4e57ac76f4527ac8241e433984672f26099404496c10c4612bc85889112fd20c945974205893a433414f82051dbe1cb41a587710ed20b344169117262a54840bc8fff0a5242c4baa90d0840b19cc233826501122b8c257973512220744102447b85a658f42d086730152335c17e847b0a4e153c34d90c3150e3b7234dc673015258f45858ee50bff1c14774454f9d8a2c2c83b4527a0f23b7c85e90cd0bfe1cb226dc03724fe17643f287eb1c3e1d5c5da80990a4e42ea169c4cd09b61dec34d8bcd091219c416990d321be054c282858912561e5c85a900306c24ed2169c4890ce213249cf854f0efe58ec77482d31dc11dfe33890c70d9e4ed48a88d1a8a9f13240a9927f0bb24f243f287eb21b2387c3ab854e8efb054ca63469b8ef613343d7869b0efe1f243c5869b0b2a133436784c91a364e7cae0877c8f5f1274046908320f641fc2ca86ff03ea141431481530992) (ReplayFast.packedGroup 6 0x1af48594057814e06bc006809100da5534097803b15ae122c96f818707de2d1c919869b08b100360c3818d001a2efc7b5400d801a06340d780a70112061c046862900ae0ffc169822f0a0a16240ff89910a5507fe314852121262db40ff909e845f425c86c8299045d0b4e31485211ece3d8c17f8f6f2bae07fa02bc1af014e022401e818700ae083623180592f56114494d82fb0101015e0c6800d035e029c044803d030e015c10685050bfa0b5a106c35d0419015e7b18f6914463d3a006c1af014e022402b800d036b0124039405784ae448401e846700ad00360c681b50c5206bc0538089224214840c3849d011a0c3446182cd099a13240a983c9001a531c169880302b622b4a0e43c9a17e083c869430d831a06d40d780a7011244840c3820d0a0a0f8485795832169083685990bf21a649fc8dd83c8836b18a40d780a7011244840c3808d1ece3d8cc4e84da80af449c8948673248e015cbb9820c831b06340da90cd0092426cb0f85a32e3e15220dac18d014e06bc0368089007a061c18681b50826097c233962b2fd21114b938a42888b425484f85a302d2187c57b838a8827061c0d780a7011200f4036818d036a0d7418685fd21320b5c2fa8509059a55dc7f4435d927a425a0dac1af014e0224036830d030e23140da835d08ce446c02184131c26385c517908e882718a41fa82d10a56264488e8c8d076615844c243f583ea427a1c6cff303ea40221aec5fd211e426430e9092861b00f429483f525350b5e84c9583212506d64628e392192425c71a90b32c3e0b4402690bf147e44720c6c0a7035e01b404481872242095c0c690d5219a012486185ab08e630cc802418d835e029c044912100da1274314818d036a230c15b82cd2b220034169830d0a260b5a186c2b72b22230c03a8257007a0c22169cffd041e400a0dac0a7035e022489081b5215e104c85a830d2b0506d605381af0112061c16981af014e01b40c687c503690c360c681af014e02240c3850905a606d216bd0bd041e432a169c2e7073e095c890803d17ea0a8c0f5923b0d6e564418780f1071a20fc6018685088a21520dac1af014e02248908ffd0826400c5af820e831b06bc05380892242061c85f8413061a434a06dc5890a0a13240aa8039064a29d400880da801b060c52093c7001a4d220c3c2d7036a06342488187098e6174130c62f056a0e0c9b441df899209a4a0d8532831b06d40c68cd5009206d416b81870916029cad081af012201b475484c90a0e04f40e898871dad0746b6c8707288d063605381af036a0244036852105ae1274046818d250633540c384610ce6424c024909f16da3fa421f86290dfe1654a57418d836a0b5c0e8848b19aa061cc439233008a029c0d7809100da081402441878b42063428c8159030e077a102c20504c242d438384c9170909862dd824309a642ec38b9008840b41c48418fe10e0e1654264820483a306d416b848b246607440b294d11d9d07460da8cd5009206d416b80a7035e02440368ecf0916197c2d09135054e3ba41698ee31dae224c76285950b8e3aa20dac1af014e0d7413081d105ae1b9423d866d0b8a1d4c01781b5047651c43a347539afa1d1e33684890c5e0abca6495d101ca126a23dc1af014e0d7413082d72b4211ea372c1af014e0d7413082d103a20b5c24e86e50e8e1d4c99c802f11220d2c3bb82951c3e42d4c36972520051d4e24482e7014e3b8c6be8d79227218bca2981eb22e20abc32f8edd2c860394c4693e707e2101cac4966100d6223cae48b1c8e8f1b940d780a706ba09843a3802f112222123a3c6e505ae1a9476f46e5835e029c1ae826105ae11ec1c7c02f112239041c7447b85ce10a601a832884c30e7c0d780a703a207cc1ae82d704c217a4214963d1d9e1a9484a80bf805e01147038e0b0a4212745b68153017d10a616b81af014e07441ae839f04c217a41cf81f30852382c7038ecf213600bc055847b115e024a337c2a1123d0b5e0d780a705ae48cc0d780a705ae19bc66a928308ce00eca72812f15ae338c2d09557012201b434d938d00911a6e24e808d0c521a6c85a90c120061af602887528d370b441079077067242ba337c0a7035e0b5c91981af014e0b5c01d92e10b42555ca728ce315ae4a0c09784670cde41a45b6909321323fa4847927f00720c9406088d88cdf06bc0538b4705ad19360328b2c804b562c0124625887e1fc2105d6770415188eb3b866e8af3616c491432782a60c9a2b7c2af24d10b7619f82dc89b7124c2bc449b8dca2dfa08ac49b02290cbe326891684bb0974ae4426184c20c44197939f1dc50cbe9cf832e86fb07ac21689e32c2e1ccc483432f8546148426685a109921c349b78ee884c30cbc7679099212a143402285a1093a03e413085f325b204fc84982cd0ebe05e48b88e1f0afe426c26c84db08f50cbe19785a1093a0df476f80f90be604fc166817926065b34241982886fb5294183c3070b42143490584870546197c242870d07aa0df426c84db82d215da197c469249e3b7c865826121790b5e1ae80df05ae0b442d0832f0ade136c03194a51c5d15be01e856f0a4216842668a25218e13242ca8a668bfb18d429591391c8200d41c744db807a15bc26d4581a19644e485e456f8b424a6c231823b09525cac61484890091136e17385a1007a)))) (q (q (ReplayFast.packedGroup 6 0x1484053813f017d02a602b81ed001a02a48b281ad008a1484a29837f01b60e1c0ed81151e2d036e054800d055e18bc0539165035a036c055802d1e9e22443758b7f1ed107b600680a922ca061c7b341ad801a02a48b280a91d22029c006848901b6061c0c6c03d0c5e0abca64945322e207ac0558409123a0e1c17281ad04360d4c26583c7077a1f2c32d84a503c102a600681af014e02a4083d85d091218bc15a83830c36028caf282890cda05641f8929326fe223206dc057001a061c053818d01b6019429080bf8ce21224a29917103d64ed416c8921017e08641c385ab035a041cb0c418d80ae14840068187091219c406d8afb057657ec332813f857619c412b9647017d036e0068671035e029c30d80a8817f19c42449453276a24b4490405780ae06bc053806d012202240068187093a02fc06d936b027e06342f98ede831b06bc0538091011200342e2866d26d6168c3958b9f031a07b49db87770ef2387c3f395e712f242bc14a987883db3b744b28ed6831b3b3caf59092827f029c00681af00da0244044818700ae02fc06d936b093a04fc0f685a3031907b676f825521950636244862f055e5324a29917103d64f9c204840705ca07b41a88353067e61cc59a85c90dae4b44b21979d084504fe2f98ece81b7122415d86712bf6115486584b921a102fe02b800d030e432477084552b42425a04ad36b093a17ca02bc00d035e029c03680910112061c02b8095017e0b140198489007a18bca64802528a645c40f593e7230e1024078821b05ca06b426583530aba248425287ca817f029c00681af00da02440448095007a02ae31782af2785025615d867104ae56342d581f880af06bc053806d012202240068187219200cc2d190bf00ae425c89c81e721a5015e15d867104ae0c54b4281f8806700f41ff820c801b061c0d780a7001a015c048848b00da00cc77290d501f2212c8028ce302b200fc051907f0fba0a9c84d403380ae122c00680330156621c05381af012201b40c380bf01b642cc04a9096815725ec0568afb014e06bc048806d0c52061c24e808d015600c409f8505288a0d84857413f8c52029c0d7809100da061c24e90b302aa20c40c6403380ae122c0068033310e029c0d7809100da061c05f813f01b7141491980db145641c209fd0d32166425c14b8846817f18a47708ed71d9e14142c484c90f6900ce02b800d15f6042c01980ad82ca0af4b25403395f6029c0d7809100da061c04680ab015a141405f81592c960a3406d9071216a42ec37f803281b700c4314849d011a0d8205fc08d030e029c0d7809100da2bec0558045040902b629084cd20f642cc23284c901f20c94576935d191102ae3148ee11dae3b1438380da812b293c99c405780ae061c86a8f6b09ba25a202bc1af014e0224006849d00ae17a409f81ff012a10a412c81f3017d02560ff813f001a061c24e80ab085200bc0568095045e09661688299069508be0d780a70112383484f85790b1e249c7f440959c5a38c404a9094815b38e471a8095212d02ae0ff813f00ae17a40d780a7011207cc006849d118a02b4908834b05a2382c70380aa815b231424e8d7b1aee3b5c7678329009a0b440008097076602b20ffc13f001a061c74880450b3d04fe02b81af014e0224006818704b219cc2d5813f03fe1484117802f0e420adc28285890bbe5cdc85d42b787f642ca117c18705ae3b820ffc13f035e029c044805704b219cc2d585e90c5207cc0068187056e0b4c01781ff2162220c15091f083ff19cc24e85a30c6608bc0ff90bb0b1e29fa117c0a70fca08bcaf3815d12ed0b4e0c381af014e02240f985e90ce609642d582b71dbe3b5c3198edd237207fc3f242b79c723b8471a866f216504fe0d780a70112015c12c86730b5601b47ad85210e0e259a02bc629001a061c02b813f056e10a41c78310856f12740468f671d223d3c7b485052672257c448413f80ae06bc0538089030e04fc16982b70e1a5fdc86990d90dfe16543678a5f06161d52169c13f00ae14840d780a70112061c16985050b121c842ef90b521760a8c37f86cf0e1a2a7216bcee91dae229c8f4975485a718a48f690b2827f015c31481af014e02240c3849d011a3d9c7b485050b1204fc15b8f6f0e1a1bfc39486cf0e9a219c3f7898f2342264a09fc1871ece162428285210c52127404683dd1ede1c8439486cf0e9a219c3f7896f128212944c44057835e029c006818700da015c09f82d30b4619d449d8ee9071e427a169cedf071e425209fc057014e06bc0368089001a0b4c15b870d027e432c868858f119104fe2168187093a168c2438169240607840798179027e3b8c16b8ee885a70b4c02b42d78e52163c367848085a7029c0d7806d001a0b4c1c6847321a207d485842d38f8a444476b422f805e4baa0ffc8291c3e0a84baa92111dd1015e05381af00da0224006818721923b8486985a3071e425c15190d90e1a1b3c1be8a9f142500360c381af014e0034048848b00da4b7c02b822f18de07fa117c057001a122c96f80a7035e0244036818707de07fe86a90053126430a02bc00d2a9a04bc01d8ad709164b7c05381af012201b49708187093a0234314805718de195c0c685050b1207fc11790af03a313240e8422f8a0a18a424e808d087e57a4a4588031771063604690bf2002) (q (ReplayFast.packedGroup 6 0xa8c5fa923b0b6a015441f9331151201cc342868b0b5a463c9818d6505b20c0c34e87cb0b86129485d83c7139503760198095001a127431a82e70642095c01e82a317ea48ec02a883f061e01cc342868b0b5a4c0c6b28027059a0b6434e837f04221f2c2e195a709420c2486885132011036e0a591950805013e0bd942d16b900de06d80e70066025406e804f1dbe053477186731d8a00dca3e876f10123b942448a190df257f47708d7d0415013e01980950122003424e804f029a165c0bf803728fa1dbc3cf818d0ce60994233808715c65cd407981bf099a07e20c6c18d006e165c0a690db091228641b38489276a1bec50c418d8ce2436a0bfc597029a41f4339826508ce5cd40438ae301e600d40c6817b11c25012057c6711431013e0198095001a41e4865867304ca119c0438ae32e6a089c0798037093a399c73581450126013c3b49117015d037606d80e7006603740bf85ff1d8905fe07380db1dbe037601980950122003424e80dd029a165c0bf867304ca119cb9a808715c603cc266803528fa1dbc3cf81bf03f305e4be2816f113906362cb814d012200d4a3e876f0f3e06fc0bc97c51fc105fe0198095093a003406e907d0e0a437a06ed079292e1da43b791170f3e432c339826508ce12bcb9a808715c6161c0798b5d015f02447ff97c502f20e844e480ae81b705fc06d80dd090e118433984a70b0e115c311809b0de2065c0198095001a040c0c681f903fe525c77e89610e5205145bd95bb156107fe04a818100661dbc3cf81fb828a4b9a0fccef71df20a7c07b81f5159242ca0c6c095006612740c68ef71dfa068c757418da92e1dbc3cf818d00d64bc20c6ceab01ee2d7206ec03301ba121c33986a5055217343b081971dd23b8476b87290536285a06ec033012a065c06e800d031a525c3b491171dba5ddc770418d9dde258477b8051028a4ffa06ecedd1dca5e6c2a140db831a039c24382a90d4a19c42e6862f2b4a2864019809501b6051486f97ad01b90636019809501ce05fc0c68ee3093a118c22890db210e175c86f8629292e434c39497cd0ee1063686d90c1028a03dca4b805127fe1da4bcd90d282ff039c83e81971d89013e0a2849d0ed2445c0bf876f0f3e1db43c29113006e05ec0609469268202bc0de964f2fd6034c027850b05aa0d643ac40e7831a07e40738033012a18bc24486712c72590c50c85030df23b1476f8037029a165caa941f981ce063401981f9006e19c424485e9012a18bc15493b514321be435785d109620b340fd90bd029a165caa9850324c107e633884890bd218bc15493b514321abc25882cd03f641da0c6c0e70ec2039c2f482a9276a19c42448a190d5e594c31784b105b24e9c32c40e7814e00cc2f48091001a042c0fc818d00b2118cbd58451040a5ea407385e13056477408286910cfa1a2c03b837b03fe53d40248a4b0e36420cb149078840b17a404a818d08c62a4c228808704a260acbc4822883ff121c84384a92c862fbc289853917a602944dd41f99d8a292c772418d812a00cc07b85e9021600340c689a92f5217940fc83af22be1f820fcc5e90092292cae092752105063601980950bd200340c697a900fa17942f4810b22ae0e6c0248a4b081e420c2ec85f8831b03dc4d980490112292c2cd9082812b00cc0fc818d0122029c04a80de83f300cc04880a701be00340fc80330122029c06f800d03fe448475c41ff801a411c0198091014e037c0c69171059a07ee9d5927e831b00cc0c6802f008a0034827876b25b203e4824875f11ca5ecc70f82a102f2024c4a59040831b06340198091014e037c00681f99d720154826418d8066024405380df001a17a48278eb9007a095c8909047041e0b3498182a30aa500ce019818d01f60034032810303f219c44d9418d83f200cc00680a700da0634a1f801b15f61484266806502060b04b25849101f2132481786710c5e4ed49d182d914320a2435785e3070e0cd41b2904083f300cc032800d03f22bec08181fb01f207fc05382a5219907ee006803300ca040c0fd80fb03fe00cc0fd80fb001a01940fc810315f6029c1529079054e267c14e90b129c252ec7ff41fb801a00cc0fc80a700da081410d82bd2c96057c7eb8ddd1bc207ea10dc00d2081081629084cd00ca040c1c9870701f213243908af083ff1484c0141fb81f200c42648629093a0234283813d049d07e601981ed814e02c40c680fb0b2e003403281ad820602fa0c6c00d1e5502fe4d98089935212944d64055a242095c01e805480af04dc0bd97f12d6d00ce019805715f63a44006803d04ae4484044805588ce19cc89380552c5502260068afb0a423cac07b912105fe022202bc0a715f602c2019c00d0066148402b8103099a3ae4054c4c92a55015e5a38521014e037c17f80f700ae58e411380899ec63da493f87e910025ee47b74057814e037c07b8f3f0a420bfc7b58f6f029218a437f94491016201c41687852e9a18e40fd80d68067029c05882a5168e3b7a006c0bf035e029c05480910112015c290800d093a4dac019802f261a1ddc70f80930122029cb60802503b500ce01980a92fee015a0c3c489031900ce0d780a70152024405f8089001a061c77090970066584c85f913921a504569b8934a81b7434c97d90d8817f00340d780a7015202440448057030e) (ReplayFast.packedGroup 6 0x1de266822f135501c6006804d006e07fc05382e703da031406e824f0a3213341178103148e288417582ed140e27bc1e5807700fa01c493b96b123b903161d095cb018a1942127c4cd048f08bc4e341ffa976003401b80dd01ee0034117824703fe4ffa123c00d21ad08be26490ce81bb05140a48f7e806f00dc0b5848701ba06ae28681aa81bb037401b816b2a9a08a6081800d01ee029c0bdc1a50302266a06ed4bb006f0034870800d01ba086c07b8037082a013405493110ede1e7c0de817b0315037601b804d05ce03740b18513090e06aa06ecc09014e091c8eb4037801a438401b804d01ee0374054829923be00d43b68785031605ec41b95f508ea130cafc418b801a401a06ec00d0316037486b418b801a086c07b8f2103163e120c0c17b0302408210dc14502623c8201bc487009a00342898163006e107c7c780dd035643ea01bc0f7006d06ae2ce8a56806f058c64780a7134e5ad408291d718f600dc0d5409b829e165c07b84c90135085e0b98f11138508464e584a51399083e21b8a028417146442941b58b3602fa0d8c48707324a1c42e4135aaea05c204dc4191009013609a809b001a013492492ef031b3b9ca709006809b0134054417f8d9e2bfa04dc09b026b003484e40dfa3d2512204dc09b009a037a02cc4c9029203dc02c40df968e02a60068f6c8137003486784cd020602a202cd7b90ffe5122026c04d001a4382028d79b0ed10136026800d028a477c06e87690ede435c4048051219e421c231979b21890146264944921c9013600695e31dcd00ce8ca8096804f1cb49638722801b016402680a7004e01b404880df006600f4028800d209258248269139042e411a02cc0a7009a009c036809100b1009e04d8033271e009a058c03f27c60b1c046d45322e207ac5ec80aa804f0034013804d013600cc81b9575209e026caa68521001a05c4097955509160b44026849d011a18a4823843f099251ac820820f0162119c82640b1adb220ac4048ba32096161c8858b4e80670134019800d1d71026e02680a701be009c00681eb013618bc157917107e24f9cc1c81ed05ca0d4c19f80b1014e00340138033009a037c04d917103da04d429082af099a3a2c42884c9140d04d68b881eb055e18bc1f882e5067e0d4cc1c93e71d6e02c601e933a80b3009c006805881370034026802700b31ae47954051801a009c0269036809f0accc20862f08a2118c02c97ab08ba44f425d849b046657941f895c6809b029c0268091009e01442909165054901460068033009a013c04d80f705a2009c05380512aaa584c10585808137013c0268033004e0632027c04d0122029c027809b0a42003c15293010162567cacb8467051a421c37340b180660134027809b0a42024405382a5260203dc2458ed7028e04d41c88ea91dc205842b9409b809e0b440268033004e003405380f700a25554acf828d041642f4a7b8057883e4342028c0f704163b7a027c04d0066009c0538ecf21361544013804d00663b3caa6959f0c52127484a8b6d0b2e015c7f4815f211e182c1569068809b013402786a5014e0034019804d013602c402882d1009e03dc0a2839102fe12740d890d3227242fcbd591d5014e44f4422851320f602941488a32836319b45d090b3026a21dc800417f8d4a3b82027c051014e026c058804d0066009c00688571dbe38bc07b83912192013c229803d0a9d013e168849d014e079c2c390d1009e107c7ff8a27004a42c2028c09b009a009c84a80510d4a425a028c0a7013602c4013814501ee4254026859111b64ffc7f480510a2644f4849409b809a12242cb809b01ee0814108835f1ece1bdc78b409b8b2e013424480271e9e53cc2818b12809b00cc01380a702fe013429080b1085203dc0a283910362012486a809b08ce118c2a441b1828a00d4168849d05324c445c681b10eda0024334878501a60c5c517404d82fe00340538857009a02c47188e2d145e4332026c17f0066009c0da84c9042201347b54211806a52cc3b4876d222e1e146579136809b0b4424e80a7009a086cc4e913704221dda10dc4510bae5bec4198211a45251247b7417f804e426c7a7817f212a009c01a814501261dbc3cf80f707ea427c847859b16ba06fca8b8fe882ff009c0a280352136024c3b7879f25e2425c404876d0f0a03dc2cb817f195a2e8c0df8519017a4c74847420b8a4213242668a2103da26aa102c4c9029203dc9fe81ff800203dcb0741f981ee464cb8441edaf520b941a696c8836320cc41d88391c3e1ef4a5e81b1012d013614c804c836b10a4748404d85a21274ad587710ed220e488b86692df6451c02685d708a238920c6d38f1d9d05fe84d8fe90c5232ca019c065004e00344c395a1031a00cc0538027212a0a940bf848b2d721cc20c6c0fb00ca009c006852102062db426689aa82ff00cc0f640e7a0ee590483e4033804e003424e95e3006640da04ac41f00a900ce16888510695009e04a8033004e03dc0068103017e166c77440dd828a477c0c0876f0f3e4b9a039c0f7017d00ce01995e30129015607d859724d500de0638576804f019401b8073001a015401e8257054648ec890982101ba436c3389453004e0c5206ec2a317ea00f41db8257036a19c454789f880e700cc04a800d01ba05342cb85210c6a0b9c1908257007a))) (q (ReplayFast.packedGroup 6 0x5d62eb8cce82bb0f2c64b816e827f1c1c0d540dd847e160a066c05f2a9e5284427944d072e59ba064d6d90e0e1064055882b04761f44191921e81575b6420c95048153057caa640a79dd261fc75c4077a53242ea038cb75087900de14c89e8804f0a5c5cd401580e25552006c02700ee4e7c013800d00ee029c05490cf2102427411f8015218a4b543ae87e32f36579c86b4015804e02a40068037219e168c8408015173e21dc86e90070e461d7488b86a52a42435a054c0a700ee005400690cf26d6427401b85a3004e00bc00a800d008a42e414a815112b2026486e8769173e445c88e90c4814f00dc00a800d08aa433a03bc015006e003403b81071ed901de00a800d22ca3db2013c00d004e01dc7738521099a0054244800d014e02a40489081213a08bc0a982912fee271c50390d70c5e0acc5a78174815300549c780a8814f0054b1c94d70152005401b963d001a054c86288d321ad01de013800d1dce00dc00a8521014e04fc028c03d0912061c317945322e202acb9280e5070a0322013c00d219e003477380372c3e014400a80770d4a009a03bc0372c3e014403b85a3002a00340ae85bd132a577486b90e5218a42e426b858f02a22d2203bc0370b46005438c816930be5cec2878067899e1ad443a4051806e4b8405440458b461c64162984f02d25c14b9d8cef0c95009e00690d7218a30cc8034015806e003400a90e1004e3b9c07c8045099a08bc03b923303fe420485c935d30c101160068015006e43840138ee7006203e402280a702ce218484081e5213a08fc033875f03fe1e9485c80cd21ba18cc44c90c52bd6435a013c00d006e122c970803b00e24b7c8678ad7218a401c85c989321ae4a0c5a3923308ce42740eb9080802b02a400a800d004e0944773401581ba02a4013800d21c201448628015213a0a6400690cf0df213340a9822f26225fdc0c689c7140e1da486b858707c6082c0ba4015801a009c11790cf0152054c2668051218a125c0538b6901ba00dc46990d70b42005433990e52b924dbc86e40158b4200548624051804e003486790e10152037437c8051213a095c14c82470b0e0632028c22f21c2433c89090810ece4392013c0a9001a01447738027001a011401b85a3218a57ac53d899521ad009e0548051001a0374773802f21c2121c37c824f004e427414c9565241e47c43b48627222e57144379315200e060c86b4027801a3b9c72480370b46335c86e90e52b92009c0bd9081060e435a028c0a901ba00dc006961f21c243140c8909d001a39247258487006e168c0289311290605743b486b1099e445c34880c7114a51420c8c0372c3e003486280a716d2168c05480dd032e08a486b850d032223c41c5917302d20d345fd84e08453003486e8487006e168c6199155200e1fa4a418801098613ec87240dd845203740548049014e003412a8b69218a096484e82830092003484e800d219e125c01b84cd02a608bcbfb93111476435c85c972514ce51bc8034283806e121cb1a805185320034053898d00a24c4212cc00d0ce6439486e86cf04b2433c37f85951a8a2fcc59895d31a7634d42f68bce84b30034862800d006e121cb1a900721ca30cc86b850d17ba05a485c88ab0491095612a804884af0124006909d0532433c11789e921c909560068255219e31cc8724255801a00dcb0f8ee7008a121cb1a8a7a81bb08a412a80a9001a431412b90cf153229fc2919278802b0bf423e807506b6401c2838141087e00d406e80c1051a005212bc00d006e121cb1a9007001a582c61990d684ab08a4006824701523b9c127800d04a34e7c867424fa94a00da123c463095d08a601b85a3001a16847b690cf2fee435a10dc6b117ed081634482b30e3d075e38384c906722e12038c03b2a9a01c40eb955683ff122cc4341ed8992251c13441ab807213245be418d82a61324c11932a83170a0c98941818cfe5d120bdc6cf0b1e2a0206ec141006a132499580c10ed21db43b787e30f0a202429640c5805e61b49898fe880fb3b842c48ede806f003401b9050809b1ab432a4037809a01f401b818b001a08bc2e5846b1de500de01b86a5009a08a403ec07d00764e3401b407d801a01f4026818c80fb00dc02680c502de1a9401b804d018a05b4053812f00fa58e402740c5809a00340c0954d020605ec06e80c482f7003401b8181009a553407b8103014e06ac0bd4181806e01340c081ab099a04a40068246835712240d54181809a029c0d2800d0302086c4dd409b8e021212026c037009a122437b800d219e081486b407d801a029c07b90d716d24ffa026c5130cb200de00690e1006e013403e800d0136433a01bc03703d901f6026803703fe01f4127800d04a221048034251801a3b9a127c00d1db653847fd407d80fa122c01b81610ae607fc03e8037009a0b9c07b8103049e10640a38161086e2aa2127c00d03fe03dc01b8edb113642ca0ffc04d05ce07fcb05908708ce19d20ffc04d006e01f4acb81ed08320b9c00680a7034a06044ea847912d907b600690b8818b03dc062407d801a00dc0268f6d00fa166c872407d801a051451b80970ede1e7c3d8407188c64d6a01bc00d006e03dc03b803700e201f4aba810281bb0524098901880fb003403e40c5899a08bc556407d927205bc1274071a976003401b80f700e2) (q (ReplayFast.packedGroup 6 0x4c0418b8419035e002c21b951e80df003c005809100da0c240a5823f05260c4420f806e81bf05e439280a4802b166c0d6400f801e534c09c400f8272024403692ef001e25ec339960b062e08841a986470459002e0328629078e013c005954d2b3e005418b82c30152059419f8353058e08ea00ac4c92a9a04bcacf828d09161c1c31f882b10122e8c29885970a0e08ec96f835280170054acf863501be119c1c282b90442052c00582fa81bf0f1caa6812f2b3e0a341e492830476019402783110992037a1e4c3c700ca013caa6812f0916005431483c9044208b411d94c725be200c8b48352879301941e3804f2a9a0f24606833e8793165c163860b06a6057c18b43c7aa9a0054048852102c201b40078467210e08841168353092a1882156c10b176d01ce2cb8072801748cc2ec800b26421fac3ab8613067d002e2ec804b055a0cfc000800b048216ec3d6895c855b0ab4acf8308877b5724af99412876f121c2a683db03550ece264813881bf037cba64033828a00ca1d7d44102fa164c3c641fd81ea1ea43d587870eca07f21cdc48f29190e462c6944102fa2602008c01108e2044a1c7c05f1a4900360068b62871b00343e14201801a08021c5c00d13610e160068b2486ff003495c437d801a3f321b3c00d1b8d0d960068fc886c300346e2435f801a370a1aec00d1f650d4e0068f92869700347cc433f801a3e92194c00d1e090c8e0068fca864300347d84317801a3eb2188c00d1f810c360068fbe8613003474f4307801a3f4217dc00d1f750bde0068fa885db00347e942eb801a3702172c2950b221e9a16bc2d7158e306c27b8c1085af0b5c56284f1182d0b5e27584e915950b561ba86d285a7599ca2042d189ae124cbf942c78b2e03dc01c82c5899222e215dc7290932164cbea42a1918e1da43f18771107220b401a81510542022c3148253092a1764baa8cbf28424f4c22691e30cc61b8425985b70b720ff43eb417ba8fe1dbc3cf817a850f131c130425b8de234c2125c00d197e3ed2105c299041508ee0068f9c845b00347dc4221801a3ed20d1c00d1f7900b6027802d029700347d5402da49e036400c802d007600f40a590371e9e121c843909f095648bc1668049028a18a4124908f034602643b88839049e425a0d1c29f20da31ec24c81a31fb9052e24384a92c26570406c803b210e339484f924f21321b3c84b8f4f206e1ca40a2893716c1013e0279095001a227c76f40eb8ce65c7a070c0f715d1025e40888332cf255bc127408d80be61c442794a10c5e0ad4362838305c21aec14480a3023e1704447881f2d3208c202bc4a519d5013e76f808d009e015c6068f6500ae04e4075803d242e07ac076922f05c2014cc3886ab012e0384b3694bf23b63c5470e40eb9ac648bc90b86ab05562ebc3638e53141e3992070cc0d1789025e01e805303d600ac91782cd012e56643b8823b105a01fca1085b523e608840708901297e1b4202bc0eb029604e491782e120f2014c9179871059a119c7b28e331c5e453c8e4823b0ee2021c3dd911505ea015c824414b827200ec23380d881d7432c075863502162dcc50640eb801a08b41668fb70c5203ac917814a845b18a483c85bb0482275c31d414b801a3e9ca308f0881d700ec02986a30c6a0b9c90b922f20f20b8413a85bb04824494076802b08c629a471990bd254603ac8c289f50bb20ddc1bc824a811b3b7c027822d219a04e49c7862f029661041598287151a485c9178489090a15ec12d9453011a2ebc1e186c30dea39c212dcf650912121490b825b279652fc1cb82311412197410d95c9140e13a4509425ba45e0b3412d903123ee416212dd217028a26fc08f816e829718bc09c814b04b6514a15bc2411229052e09c90cb271e41e4858922f059a090417987b71c3e052ca5f8f6509f2218a0a5cf652092052c431422d9dbe584c8664139801a3eda08cc2750055013e08c8edf05de0a34027822d056e0a34177804f052241e4546862f28a604e412dd21709124d5c2424139882a023660589e32b1600f402981eb005645c4a29862f0d56485c24484850d3e103473884bf0a3e15c43618906809f003414682e72b3e3c2414a829905223ebc7e48fa72b16013c215960922e200f448e8f951f863f1c04681390bb22c6208cc00d1dbe3edc1468119045b567c90b922f08761aac1168a37053239b45d7422d851a567c21d86ab245e485c7be8dab052e2ebc7af4119856e0a4402992170912046483c803d00fe038c31781eb28a6121401581231199046691782cd00a661c424492172c260adc148828d05ce08ec11682f70c5e53243db84850f1e046413593d106f215ec8448a53120e1ca42b890848233122431784850a0648bc116921702f200f412d81eb28a6276c34f837f024602f408c8dd0856f0a343028f6485370a6c24242a9835e01b2152c29d2a490a8e007806c85370f5412c857c80ef18d417381af0a421c8421b8871258601da09ac1352a990a0e346851704b210d42be42598a2e1bbc242425792621d3a123c7c70fde2194419824684ab3db42ec8f6884a3141ca1c9294849f18a497942478cc617ac3a6422982b2533c444420b812e443c5d341e590a240fa0ebc8c120f1068e2c981a28357121c2a541918c522e2a0c3c00d1f9d060e14f85bb08da02620bdc597223d) (ReplayFast.packedGroup 6 0x582c0cf9087019e3b5c0b5839910ba2e3c47884612369033e00e8e91019e48cc76240cf8612025c77085851d7203c476784190726421c0cf960b0a1a167424381f3064a54a43528ee519fe033c7718461053646d45f184e0819f07cc2dd824117561fcc5ca4097812e033c14e8eb8819f00747488309012e033c09d80c12426419c9118017056a05e405b8ee5280e0b343ca8ee91072093a067c01d1d220ea476b4097803a3a449458ea8803b0074772808b090e03c418480cf0b0a168c25696710cea3b8475486331dd2142476e810f012d033e00e8ee50c5203c47678eb903f63aa4a6f8769019e5c0477040cf9d72007477280f11d9e07ec75494df0eda1e14099820b0df2504c2618942803b03c4767825b0cb21a9400e8ed70d82054476b8ee1090e03c47678ee90de21ca420d80cf0cda529421b96a8819f3b3c76b8ee908363b141848ee304da09045d98b1f086e0754202843306d214f45618b9d019e2f1a00ec6a51dc21964287851101e23b3c6be8d79003a0acc43a8ee304063ba4ac487291d8a09b41208b8084b735f46bc829905220a547728ec50d7e3b5a0fdceb90612144c0788ecf0cb23b9414c93110ee21dbc3dd879f04b60b3405c8179033a07ec770425bac663ba2123c2991c3e20a404c8ba7025e51da08ac0f11d9e3b8c7748115048e16849628eb8848f582c0278ee901e23b3c18484ad30d6091c2aa84891d223aa475c8ee50116141c14291f4822b3ba47708729022a12b448d84870b16013a08acee91dc21ca41848ce5153503c618480f1260e0452078c3092ea203c208acedd092a10fc18480f1022a091c754808f1dd244ec77286291d720944027960b300a421a123cc97081a2fe208ac30901e21684a4a80ae81e30c2489582471d720454770830900be3b7407884ad0ce608e43788ee91dc61ca42c985d91a7903c62c38ee11dd21ca4184805f1dba008400b811501e2135c0a7825b0ce63b8a123c309048e11bc7724247822a3b8418480b1095a19cc3788ee91dc6091c02796711d52023c28487290c520c2414282a38b1e3492142c3090086017cae642478e5218a424c85210a0a162c37f897312ea3524123918f1a6d02c63148ee109320c242c385a319ca3ba402787290a0a349400b802100be03c476e843f09ae258c05841159dc20c242458489090e3a44772804f0116141408a8edd021e025c7744115a60e0c22057c5871d720c2475482a31d2204cc057804f0b3a3b8477484990e525b6c408881310361e3c3f387a128125acc0048ecf22aa4c1c76e40af85463a4475c8115015e0a1476742b99dba08e4af740af9dd23aa40998587061202bc40182b9092a3b7402f94a1109e15d42b8845f2a7e08dc24f976a85730c247548507011e0ae47728629197e4c9cb7b8edc85730c2415d819f05ba1224263867105710aee0d0968e85730c246be8d7906ae209418482db057d02be75485072e365a4c77286f9091202ba08acea905463a4475c81151dc10a8e7548eb90546013c153cea91d7204dc08184cd099203dc556817104260b1c76242a38b3a3b8414ec2bb1dd10a1675485871d720a14027859d1dc23ba424c96b30e5224d2142cea90b0e0c7a130ccb7169610dc1eb83db2d2104560998587093205f4475879b1022159ca0c933d022907f624480e51871074611c85d9152905662b4856b0a0613544aa979c829f126426b85d927a61fac3f48839102a15942b5847502f2486c33540c98e52032209fc48b033a325c5a78107850202e2036c733034201b2064ca8514c6129454d40b1a7761592055d09d1d9e0fe4849408d861a0e14a104073ac3e0c22006c491001a18b403984850a3a2234006862d092201cc242851d22ca4dfc336888a80e718b4347868d0d061244164870f0cba459424d937e801b0034272928b04c101b620880b8804b413482990471ab24142006c62f09221214006867f0d22039428d8025000a459424882c9289e1cbc00b801b00da6174037c5a530d501b6c38866d0ba2223c144400d8922121400680258922121415a83830512098409080a2801b00142489881289e1cbc0af80170a3e02d42b884a930d619b4234800522ca12440464005861a18bc248800527c250fc00d82c1051219c450c83cf062e001457d833f064a001457d93b50ce2124450c93e1287e006c160862f05120f3c14282d90bc61bb45de84bd0d5e0cd408394d7061204e411d80f5099a040c2648ace800b0ad4acf8309056a567c05880050bd2041c11d800f020601cc09c40058162052c15a848b0c5e041c17d823b0cda2dfc32d85b50df20014012871906220d4c09c85950262077a002c33f047e0c5c006828f03fa0012007c52101220a8a005c00f00da01bc0648293001608fc0558317297604fa005c00b061103260a5806f00da003c064916d027f0b1c1a940c9862e01b4007806f02920a7419283112fca5d32037c06f067e2bec0a5406f81920cfc18b806d00de003a064c06d001e122c00594bb067e50c4097830906a60c4407a85070dfe166420f919080df0a5c0a780c880db08ec036848b02b2028c153806d091608a4007814b045a14140ff831702aa0742036d23300da0cfc18b8353001e04f409f406d83fe08ea007c00b06120244036800f02720ae403780fb035e002c08180bf0b360bda15cc0fb0296))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc0c5814d03dd07ee2d4820683df090443187710f765a8418841ed8d2219f42674169a40605a4216915703c22ffc6a3401581f600520efc003006e08ec07d8103017e166c18841d1845a069e01b823a808f011c2104195829a05ea0c5c14b05220cfa0bac30d02b3002c00281a282af06244cb41238816048c0d3414f939629241ed8a82828712a436e84ac822b1674b8c408982060222087c341069a0d4437987b8820f121c437819d020e325a086cd3b2b9234e2078c7290932017c42794a10ac605e41668159106a093a072c08f04a1033eb4e912a81871a248a040af80be02d43ef839700c222f4119836280eb118cc3e4037806e12242d080cf122601d400181e7298a0bf425482fb04420c4418685d90b2a1b3c329830a80eb244c03a80cf006e1684002832901f252cc9cb876d0442471c5cf92c905f501d64898075029500de03a89130296033c4898037015e0ca4087829911f20c42057c48b045100de01b891306a500de48981a3019e244c01b80af03160ca2057c913015b002c1864037819e244c05684c906120bec2338311250600dc19440ad819e244c05683170bd2141c0478075061255d4194830d05324cac293824b0ed102b609e829706720c2419f84c9181a28ec995832880eb02b400185a12c7a033c290891300ea0ca45c484cd0e420c3400583110992494485b407580ea1684a62835b015e58f4067891305f6068c186822106a6125423b4075ac7a033c48981a301e2244c067963d015e02b424583290006068c03a847d05ce148426693030992054c1c6810b070a0a7c68c8327182a2d141f18316815f02b42d0891301d60c22056c0ad2c7a033c489810d0652122c11483530a42039400580af05da42dc38180c281cb1484183835d06fa0dfc072410d922658f401780cf015a0c5c0d183fb061902b648980ad0652033c2d0842d13c20d4c0a0963d03460394078c6ff0621039628381ec819f033c07280f1022a03942d084870a1a0a6c48981b102d2043418841158d4a043e48981a2821b07d418b40f192260aa2072c913061903860278322819f244c09c40c38b2a077a034c02f24221dc43b687bb238e0bd4936806881631a9c38d40af800a42dc0aa8364814f14d43038956812f190c242407d8b76438a014c05f109e54fcc3880ef005100e60be82d2803b163c0644013865e06aa003c729029d000e773830900060e4c0098e910916001c09f801d050e3b9200ec01d009e000c18480131d22001c09f8ea90286141c04780f11d9e1c1cb6c8827105632fc4048edd0a5e553c2cb8eb8800f004c74883090006007402780f11d9e3b8424c80391dca18a414b96d923d6209c75c80b100f63aa40038143116500e60098e9100060e4c01c888b01e23b3c00180131d224594762828f1dc2122c1c9801d009e19b4771826d1dd21bc412087030e522e048ce8be680730c240098e9122ca3b14770848b00060e4c0788ecf00f63ae420c80390cda3b8c1368ee9086e1bc41208729176500e6001830900263a448b28ec5064a01ec1c980f11d9e00e4771811504da0904202843106d22e5a01cc0131d220c2403d81031d723b8400e804f2c823b744ad84cd09ae1324070401380263b9424480f11d9e000c14a801d009e055c04883931afa35e401c8eb90832245451695ab059a1dc48b887d30c5e3b1415b8ee30cda01f477084c703fa2d3c07286f902e646c4a9b8b548073000c00e804f01e23b3c1848ee912263b84453858b0e52095a009c01d009e07bc001ced7000600340098ee100fa3a42009c4890612004c25682fd10fa02ba009c013003a013c0788ecf061212943368ee31dd211a4aa78eb90b2e1b3c20f86dc80271224184957d1dc6004c770987d0571004e77483090952161c00e804f0aae141439486f100265284c32953f059a174a009cee30612074476e40039dae007402780f11d9e3b9400180131dc200e4748808b0532176c00e804f0c520c243fb95e91dba5284c3282cd02e900e676b800300263b9424584a9016252ec05740138612004c748848b027e4a0c05784a8802700740278ee50c520c24045801315ee21f4754850700723ae4b2d954f23f20b3476e8727092a043c3334039803a013c0788ecf1dca61fc7744013803a013c0788ecf0b42029a001cee5003a013c0788ecf061200e40018ee10b423ae40578ee9027e61fc74840039dae000c009807d803a5fdc0274039803a013c7728ed701e23b3c18480971dc2000c754800703123ae42c680390f7e3a4414c95ab1102254a01cc08b00271efc74840079dc2007402786290612213c05a8edd00864a7c03e881d09b5000e00e804f0c520c24047800302f2213c05a8edd0086136a001c10d011e00740278505093218a40788ecf00263a4414c806b264e1da404c8003000e4dda009c499003a013c31480f11d9e084c7628039027a4de49938013087e1e8c76e895d08c23b8a04bcee5003a013c184887d1d52025c74880c3032a0a9a061c309016a005cab9409781e23b3c14c808b061200740278507012e3ae4aa788a11db9025e00e804f0282141c0788ecf0532022c6bd8d770612537c10587710ed21bf441687bb197e508476e94a1109e118416681791dc65664a1482f526ce0eec2db823d082e030c262401d81e20c24243801d1d22025c770859d0a1a) (ReplayFast.packedGroup 6 0x1203ed0df01be01f484640df8b76420a06ac00509161184c3e40a9800a00f406c408d8152029401b808d026902f625280bd0616139c53640bd89d213b453340ada94629aa054c005014a023401b80a9016a005ca729305221902a600180f9015a02a401b808d17760294245957f015b02b401b8103136612944d440ad800a1334052808d006e05c400682130342040c245855730d612a467f80ad15d62bb406a8abd01be0384230861505062bbc3998af30e7e02f2070d4430b2e3bc206fc00d042600dc15e8673158a510c0fb85970b36422206ac0050c3254a4b4e967a817b17c4aea884910be504456a8be107822bc41a38ad8815b00dc08180ad135a13cc4da40ad800a029424584a930d6084c01b861517da040c0018b6d2a52466c4ce40a9806e4fe2052c037011a05bc09480a511950236046813f0009029601b80a52092001405680a929de000c01780930eda132407c8d04815b001405280371fae02b400192cf242e05e482490370a0e214441b40ad806e029482480a5006e3f647eb802f27be09a2054c037074d02960528091011902960028091006e3f640b780f7014a485c4cc95df06f613344e289cf138e13cc10840a5806e3f64048816f01ee4fe204cc1e5106d025e2649048811b001401b8c9730164aca039c19f09c101c616d800480b3525400240518a1a167490584870e22136414d400b909a01c2004c4630005001602881df000a002c03280e0800b02940548003011a118c0058073076603dc18882210b9e01643fe87fb03461e0c3f18005065200d4656800926420c32046c0970956122404c81a280e702340398329000a02640c34073811a03dc054800300e6014401a81fd0696146401a80f703fa0d2c2cb84c929660c643b6876f0f0a1e7c4048cad038e06fc29980bd02f20eb40968387064102a6028806503bd025e02881df015202340288005065219c42448063006e0d9c0f780ad0a2a025a056c005065200dc0f481ee8153012404cc08d00a2155c0e8831100b20bea039c12f029a01ca046c31101520264046820101320234113814a811b014401b823b02ea0ca404c808d03f102a618880a502ea0ca401a809908ce014401b800b0b321bfcc3f814b0ce60994b9a808715c603dc0fe818d06a60a34be283a1062902960d380508133077c028c00b00a204e2046c12f02a601ceaa6832880a3002c1d9830d045a1624282815900a101ae054815f02062ab2028d4e7065101162c384a8801f04c401c400b808a0264007822d0476168c18680510346002c194806b0c660bec18881f50e52163c3678169062d01ae11d806b2bd60882035c1a3061a002c19485a305d60d84001807301d6088417d80ff05424f4c16683170fca230c414833f053e0232028c0450132115411d40458132003c116823b0b4602940d18045173e08840f395eb0005011605281a3013208ec0a5800f045a0bec022961f04420c342ec93d30fd61d5c028833f048217dc3678310808b02940d180990476168c0018175065201ac0a580ad03160a540228316815b02b4c3c406b80d60544be48316815b0bec91f814a814b0264007822d02ea0ca401a823b0b46052c1758361090e0a641868629014a0bec056800326264aac8f887710df220b4b1a942106a616e42db8117066e1b8c0f88400815b18a414c80350b46121cb0f8221087e4f4c19b87e506a6144c12340a5861a12640a58629053200d42d18487014a119cb0f8af7062208842c7824703ea1ca421f84d710220c5c2b5833702f2475c1a940a5861a18a414c80350b460bac1b0848700064c4c8f887710df220b4b1a942106a61a8498c8117066e06143718443088219dc3e7831103ea0e0204cc09903460014194800f014a000c0a2822d267e00e4110963f06a502960d1822d01ee029417d830d015a58e411084d727a61fa440084ff062102b60028329028a052c1728039062e21cc1a940a58cda00141948145032e03dc0a582e5062e1c6431b8311067e558c8c988628133026417d80f7014a065c0a580ad0652051401a95650ede1e7cab18310814b003c04c82fb000602940568328814b00c411681af028a4cfc01c809304420d4c3b784610a261e7c9739241062205e420e831702c6049c06f97428133026419485e90c6a003c11681af0b2203dc06a8003020602940a3831729a64c040a58385021609b48cd8ac0814b00c4052816115562abc25289b2814b08b40d78353034a0294060944115462adc3c8911302d6151c3c28799062e2ae406983ad038103560d795972a9a55541a9812f26ca088204cc00f045a06bc0a2830d13ce0cfc2c880f7035a00f41868035028a17a411680930ed21f8c9e9820d0441003e0ef8065001e069c2ce850d090e14841868145006a02642f4846701d6079c188802d0346107c0fa82030c52091cab2820b107a0c5c3db876d0df20454b1982f90f0a06ac1a982cf098611245d2409985f6069c0078145061a0bac1b0835f03be16742868037090e03dc8438463044202640a5978f03460ef418889e70542166c367833f062e2bfc605810f0209026607b8035028a1674286820301321da43b6876f0fc61e143cf844d26421354004857f01aa05e4a0c420385321a940d1400f8b3a121c19481df0a02003c18641fd8b2e0b120fcc1f9296507be17d823b0296)) (q (ReplayFast.packedGroup 6 0xc07d86f100e202e406793bd0c122c2456686611609033e0028059028d023e00280eb00c20224b058f31259e000c07d90d91b5e36b424384ab05ba016494e8469000a213ca5081390d2a045a030c005011203ac02c8557011e017c42787df01de54fc0308487095a161c7b68005259e03c47b74061800a01642ab808f109e04e402f87df01de54fc23082dd00c2178433e86d701d6368ca50968d0d2a052caa8849f0da5023e0758f63000a0394284808f0aae4b3c00186250c4e033a072c0eb00b23c5a067c00500b20b6c89580b90042016cb52828a811300140a88673022a04dc0448487019e1bc40758059259e000c07281091e423cdc2278f768213000c39481911e5a163c36780fb160212940844151822a04dc33980eb00b23c8c7c78f391f165fbc7bc411581d63dbc0028089090e0b7433980cf00b2017c3ef884f00c604e4c38965700c260ac242953f094a500cb4694a10d2a045409b86f10b1e23b429d86d2826f03ac0678f6681cb3e047c4801d1f15033e0028089210e19cc067408981d60294002867301d60164967800302b60224ba98f6702a204dc0728f231f1e023c284980e81cb0014249843f01d60164967800303223c8479b80e51efd0546002806305ba016402f884f294261c43ef81392cae54fc03084a10295022600280eb0ce618d4967815102ae4c1c0444157800a0164075867302b605440ac84a10de2129496780030486055c0b48f2f1e723cdc2c5827282d3001402c80eb0ce6056c0a8815909421bc425292cf0006090c2dd81570c6a05a47c78abf260e04da0b4c593179616c48d7915111e90546002867301d6016496780031e8a3d247898f251e963d0c0a886290e5214242c6838e82b73e047998f891f163c747bd85250c5212640be97f12c4d056600281570ce618d496780030b76090c1564157800a19cc16e8059259e0c041378139017104de78c8f2d1ee23ddc0be81370c52126499388032c4e3de20a8cf451e9241f47a581911e81052e11b85af289a12120a3c0b7062602e402d96e2827f090c2dd81b72fa60a9209cc341281504d6002862900be1ca415141278e6a1bbc45a4117a33e2c1a061c5450185045600283032941043e0e7810f0e921d14664410f99961d2c6af410d933226b40dd89a6821700140cc96b081173da47b3808b1edd03ae5f6800481173d8c0c88f6c81133e1427e8f8080df162428280ea80b30014037810b00b2043c4ad808b011219cc39b8105259e2fb416d912b017200840c498170b4a1c840868bc502ee23ca086d5f308d22f140bb8b371672139c59d40e18e061bfc85b40c98d9e1764086408b800a4c1c002805921b202240378673020a0b742f2895b0192022c07081af17da0452070c00512b603847bc807b20ad038600290d901c201ec0c48f8d1f1602e416680fe81c3436426b85a520ba41842c486cc81170014037808900b24364064895b0ce6042c39b8105259e000c0458117024e038482e906109a2418a093c005259e000c017806f0ce60b742f2808900c604b4082810b1cbe43ac877905721da0d5c1fd94c1085e42ec00f80170042055c0ad97590dd2054c25291571629045e86c81af267e1694875855d029a05e40bd40c9800a4b3c00190f907ee43c2044c00500de19cc02c82dd259e000cb38848725de1904c1580c921b2043c0448f8f20ca4cfc8784089800a016486c92ef2ce219cc4ad8089022b3de47c58f3909ae176467384a52fe90226002805912b6436424386410c4e59c433992cf0006022c044906120ae135c2ec89090c4a339c2ac8d968113001402c90d92ce24b3c00180fb0b22022202bc72909ae015cbc6410982062b9a064c06f0216016439b80050192163cb3892cf0006007482880fb01110326002967100b200149678003209603ec2cd808880df0014984800500de4b3c081406f800a045408580590e6e04b4093806f2ce2121cbb384e30192412c00292cf000603ec4d940c9800a4b3c00180c920a203ec08b90c480df00140938109020a01640858737022a4b3c001806f026a04e42d28cd7209e4354861933f1ed504e60028105085e5d64266872130de09f209ac00500b2049c084810502161cdc08a8139026a10bcbac84cd0e4208bc13e4135800a4b3c001813520a104e600280590272169466b8a7f1366256c2778a7682730014314805900de0414967800303125a1c21781dd051a5d64266812f0e4209f417f802f167a478a09ac1af01f6166c2d28afc819312b42c380c8824f016408a90d9024e04d4230806f0272431a037c00500f601ba09cc005259e000c07090d120a650547b74135800a016486c84af0b4a062466e929f14aa431a093c0052ce2121c9779767218e0014967800320a64cfc7b74109800a01640858737021204b416e83571c9e001409682dd00b2042c39b810906ae049c98486c90716379c50a8dee824f049c096c00500b6066405a4127800a0164085873702120b741ab80050216016439b92cf000603ec5848e3b000a5a3436487291cb6045e26b8af882130014967800305ce0d2419d839f181e39240848e371c9a03ecc004115800a4cd40028189022a121c06784aa822b001496780590b4a12bc234810fa60e0012012c0252095042e00282df033602e2082c46f000903ae017887e81c34c2400240df8c1e) (q (ReplayFast.packedGroup 6 0x63411d8007033500d601f819d0072080c0d380450346164407b81df02f2011c94581ab006a144c11e80db227a06b201cc0450346066428480c1008e08f4139803f033a077c0bc81130f221e4c3c2876f0072587c001803101f2034c1928175193e06ac20186c10359011e02281a3007e06740238719047606b403581990a1204d40cd406b808a068c01f819d008e08ec10181a70b2603dc03a846308c201ac081818d2b9205fa03acb53044101ae01f819d0406069c07b81f9090e1904023871908c611842528103031a0a3cb0695c9019d011e022805f007e067424381df008e4cb4b8c815726fa088423080a703f1011e0ef804500be00fc0ce8487045e011c2d18029094a04e411d828308c2467c0fd404783be07e401f819d008a017c24384a908c200e4b8281ed2aba59ba01cc199008a068c0d380fd007101160ef8037034e00fc0ce848700ea000c0cf81a102f205a40cc8045222601ac0d5813301f600bc049876f0f3e06fc2cd81bd0eda1e14060964f24aa0fcc0888359008e4e52035c169033200fc0ce848700ea000c01b81a710de017c06a81f9031a583422f81b102d608f40069233035a04fc0ba404582d2066401f819d090e01d40018037034e14342ce81a50f0201140d580d530d600c4afb84c3002606da022c76902d2066401b8879034d00fe290808d00d606ac0d18505053a444c0a9803f03324e640bc81c712a2000a01fc03f034e068c14e87e303ca092c001805f008901ae01f81a703460a743f1911300f606649ac8179038e077c0018045abce061a01fc1a3053a1f8c29081af0b1a01140d580a9000603ecaf3818703be06540bc81ad01ae00fc11b84cd02ea23440a4860b033201ac11e40d783460a743f180a90006579c0c381f9008a06ac88681df29ca09dc097817901f616340d78521046e133408194c711a22b54403880d03321e143d0806b01ae07041ca823c815301140d5829d0fea071c01d817901b25b4c14d404583e20a743fa81c702f25b4c0c38463008a02a40d682392ff107c6001947f0ede202429081f1034608dc9ba40cdac82033214ec521053a02340d1429d853a06ac401877c853b200c0f881a3298e04f40a4819900f6069a0f8c521011906560ca800d0355065688981df02f2017c0ca81a704964d640cc40458a0a122402281f10932066a14dc463030d013624184890cda540402684ac852f122458941b3835e0a6c0d98a49052e26b214dc9d513360a5e128837303210a3e2d68c2a851706bc135819313d5026628688ba80b3016404c400599ca0012014c0290009001e0038004820f041c002406d80da0012143c87d000901d603a800484c3016413040af815e0012055c059015500b602c802c850b256c00240cd819a00120aec15d00090a0e02c91ac818b0164062420f80b2083a13ecbaf000909ce02c9514817702ec0024271917a0012137c843000909b63ef800484d70164438407980b201e207ec05901f909a602c8b1084cb0164613426380b2302212dc059171d095e02c8bac84a31014002424f80b23822125d4c10009091e94f800484874b34002423d80b2423a11dc059213d08e602c9898846f01645b640e381c60012119d865000908bec388004845b60540024229aeb2001206cc0d90009089eb818004844354fc0024217ad1a0012109cc97000908468ed8004841b5a740024203ace20012100d221000907f6917800480f701ec00241f9a94200120fbd30b000907d602c95b483e34cbc00241efab0a00120f4cd250009079e02c954483cb52fc00241df909e00120e8c0592509073e9598004838f485c00241b780b219d202ec05d0009016e02d8004835b016484d41ab80b23d3a0d3c059206d069602c8e0c8347016484b41a180b2381a0cfc0591c15067602c90948337016484e419980b23fa20cbc2e1000902ce05980048327016421b419180b210e20c7c0590865063602c909883170164165418985c600120c3c0592125061602c826a82fb0164138405380a600120bdc05904d905d602c9068817302e400240b5816a001205bc0b7000905a60ce800482b706240024159831e00120abc199000905460c98004828f0164793405f80be001209bc0fb134d01ce002807312b502f605e8a7314ca13cc53c4117851a5954005411580b210dc3ad8216821308e400241058b1e09ca078c29113c903ae00291b5033e5772005c059001503965b88330819f2c1458385eb1605029602c83eb2c5e0fb2047c059206e022e4288f2a80d3001414c931902f2485c05a80b90006010c166806881130014a9f98652942213c1cb8b3e80c3129467b4059800a44ac02192cf0006018402c8a7a80e31674286829a8023444c008967e80c300145f681051ed6001416d800517da0014967800300c2022403894a1006e19cc045408996360012038c061011212ac038842f000a4b3c16d93070626098c2344071800a0184173839f05ba476c1aa8bed00e10226002806105ce0e7c16e848b0112476c1aa8070811300140308037294a122c044808f085e18d43908737262e001413183792d3a1ce47b7408fa2560012044c005225611f401097c1000901c60028da305ba369c1ab406180c201c407580a480c301840758f6680e3018404480eb2c163e1400280610112582c07580591e62121c255808f259e) (ReplayFast.packedGroup 6 0x9b4076803b2096142401c8012803b121c0b484ab00a602d4117803f0b3a1ab4320826d2f96098c04386170b85004e02c8f36800f121c00281b7007e01d4084859d00490016002866d000e00740068013084e1234254862f052e190429c85d4803b000400380050cda085c00e863503f2077cb1f862f0d4a02bc0cb82af056609dc02281390c9e05ec8cd819317e60a2c384401d800a19b4003801d0152011c01b848d0b46493c0d6803f084e020489e89ff035627ca00ec047091a437401f801d21bd011e003800d002600dc002848d21a6168c0d680a9007e436483d808101e227fc4f9864f0e7627f2003c0470b461234002804d0cda1964287806300e2019c85d90b5215e001c85c407180c6196428780470b4600dc03390b280c71964281818700a6011c05a817900020b3410180050cda00dc006801307260a54360808500c6436483d90d32002106c12080c1022648ac1784063808e080c1c9800d010a1234002804d0cda00dc1428053045e049c05a85a3002605e403190c7003a4312031c49309ae018c80390e50b1e4e2a031d78d21be40249e980c1284e501a023c48d000a011c026c66d00e9011e0238875015621cc352862f0e32014c0028063091a19b40c38485016a09b414285110a1e04e404c835504c65624252917f2dd614f4044404780a60014246862f0d4a21dc3368187021212140cb86f1016a08bc13686c103264d5c09c97cb01320d548cf8185094a01fc00d81b1065a169a009c04700a612340268075016a004c038807281335f2c09c8003010e00f4b734089af9604e48cf86d280e73da47b18f671eda001c7b74013800a1b24a43809900e612d4009404d8cda0012023c0050cda3da40028f6f01520004026848d01121b3c25280471e56107c2cd8142808f0014026848d0112129401f8f6f1eda00dc0238f6701020412026c0311ed23d8c06d8f6c800b2e84002826b035e043a002c1bd091a001402681e5294a582c3788193124a4362026c1bd038e013436185bf037d00160de848d02ba001402686c30c5e14fc242400583d207042ab94a5032606f4246862f2b4a001410341e9a94a414a0f2c1bd038f1234b3a41bd837a070624684ac821f064c526404d821e01340dec537052d01360ae859d000a52940c98207052e393c026410fa94a064c0ae81bd038e07040878e4f14b507060de815d038e07041a18a5a838f16fc9eb41c1a94a033c0ae862f091a21bc48c848506aa1a1c29d9237076906f636381bd037f057452d41bd8d8e1a4c315848d009a12120c8c251032101ae128806a80cf019cc2f41b182ba1c4c32286490b660cba0d6d4a50cda493c02384268357156c0cf89f0834f0cb41b688a2834b2e4c5c884ed1731068e03d848b00a6061c01d80b5221a056413a82790056233424241a185e648041668043016d067e1cb8246831706240a880b882bb018c0cf8487095a018c0cf94a50d1e1a041a2833b06920c7418d859d0e6a1b640c881a300a60684351826d007a144c63c8c8f052e151c0c5815c8347018c0cf94a506760d2491b83450322093c0318ddf1c9a03ec20f8adc8343014c01d86a2833f067c591806314d5067e2648e2e819728c406589aa832f01740cb80b6833b08fc52289ff0e7a1d044fe89fb0d1202c20cdcfe111a241e20ccd24f084e065631981b72949063614b81b682af002411040e58a26121c2428053016a055c0ad822f030e138c26f8075001219fc3468691019e05d4bb382330e6a002c0c5833503261c7460c828101c905d601e817502d2020a0c3c053016d060e24481eb28a618bc0158697090905fe24c858b2ef105f604187db000501d60048088808f080c0234065894a01d2020c0650081040e032810282f701940be408180ca05ea001c0810005020e041800280ff01fc0014087810e000a0bbc267000505d612f800282d3119c001403b8076000a01ec03d0005014e0298002815f02bc32c4115835e04520aec3e7073902f625280bc800f163c003414782ba05da078c0f1000104fe243857282672dbc82741118c9a000201fc03f0de101c62438070820f02a493940ff92e2000207ec47f000103ae9ec800081bf02a493240db815244c206cc53b0435035e243885c80b7016c11a408180a60202041c053010501fe029807e819f584c00140ab83125842054c2450001029e02f845e8127085c715406d828e3cd41498f2480d70dc40c8404580be0112023d13d03be085c02f83970a22117c138856e808b08cc22f84a1072e590a01fc25900d900b60168b4e80731ca40f4403597fe45f405c402d82d2084c14080b8802b1bc422d4001833600040018045034e005411d4001807206b43148045034e00d40c3803f033a06941278065038e07f40168467059a063412980ff0bb220cc0d18c211c3e041c06f8001033206ac0998403030608f413e8174808b08ec01b81a3007e067410181990a1252949278039006a06dc23380aa807301ac0d18035030e00fc0ce8487050a08ec3788039034e168c0234039847601ac0d18045007e06740d7803904d606ac94580fd033203dc1d7406b807e1a940ce4045806a061c01f819d090e01140d380370b46068c142823b0de2011e26b978b0335011600681ab007e067438c80350072068ca09848701d601c201cc035030e4cfc2c880032c26)))) (q (q (ReplayFast.packedGroup 6 0x574112885b020e437c863804708c2009c02684c300a2504a014c0190122004c0b6800100064c4c3b691c7005e008c0148057090e190431380010492008c00193130eda471c0178225218d015e11290ae8053006400180f900024c4c3b7879f004604bc014885b217500a6000800326261dbc3cf87710f760a640118019025e106405d40238032121c0098005209e00a4795802302c6190482086270492414a011c0130052023c0018f2b004625248234023802600a404780031e560014827800124221db43c28771107217bc00c812f00ae08cc2eb905120a618a410586f90046130ca09954b2095015e0098029011e000c79592110eda471c23080df209900a60028013209e000c0008019025e121c919816b02c203e4018902f20823f5c060823f064a034c3c487870f561d8c15292bf2886411c2308029095101362ee8232808f402493890d8804f341400140239fae03e49fb40198026000c08180270032121c00280470d12008c4d183df0d661c72011c9990026008c1c983ab0326269a011c04700460064002804d027e42ec859858f017d013602683d9134e26a402b89b50c2a26ca02bc013017e1d2c829404d802657244da804d04b626ca026d0bb0d9e4112023c023003226dc06b84870026000c37889b9009a269c0238192809b004c39e9052804700640018001090e004c29080250726008c4d6859d0de226e402389a7083e015c4db86df009a0f149d889a5136a1a64385404d890e008c4d680571332268c06889ab0a6a01342424057802600640128023135a26641ef8541134603444d5404d890e008c4d6859d0de226e4001801300320094023827b07d1011e1c9800100d606441ba83d107b226744da89a3136e02a411f97608047004c01289990032121c2c381bb095a04340d9810103222f74b8c81388033121c00280a30032008c075899e804b064c13589a68047006400180130002121c0518005004628dc4df8a010006004c0008487014600140118a37004a064c09f93b114061bc45098a170e82414a00cc019004f03e4001402581f6000a00cc019133d008e07d8f2a80330e4c24380a300060004009801905de0ba44d389a1004621440c8801d80020bbc4d3823f01520072011c9b30006000411f80a90726004c79589df003b0dd41b489b5134606d40d440199332121c05180010026267400c82991e5601ac4d381bb017d00664cc8005090e028c00180010026413c00c92250ec61e7c00e8f1f039e475c7c18f8d02f2071200ec1311331006600980051e35004e0118019000a000c0008037090e52949279233090a01240cf8025084e185400e829926261dc43dd8005294a01240c58487090a140c92792330b46080c0018001006e02f4570853d055607449ab803323f60b340138012804700140ca802308fa00640028003000200dca5282030b46493c91980b70092109c30680b9002e008430c861502a2498c10f86f104ae241c00940238006493c21380050032529402482792466493c2d1848308fa189c0018001003a00bc14c91f10df2152c01b95dd00462b8200cc00509ba000c01b8019091e621c833816700f6484c00b8201016e05e41668279090a067c023907b1fc24204838813b0182501c3ca879110721f9c66795e70bae029c83b4047800600dc247988720ce484c00b80b704f212140cf850302ce168c0d3924f294a000411f8025084e186430a81a5064a00ce85d90b321720fe48574025800a065200cd4a501fe000c0028019033200767b680371ece121c31982851ec61bc402b8f6e8033000c000803726261dc43b4876d0f761f8c8e381a1047e466c83d86332bce41da009c03721b240240348f6e8007000c00294a5036e000c0b4924e800700140018487095a12a40b481b6800f2144036400380a616740c380b5003209b407480030076046488640038b3a014c00c826d04c602d409c822f2f9600740098487007e061c00280250956021c0db8617000609e435685c28007014c117859d016a0064be58013003a09b409c8263004a000c01e8005090e12ac0db80870c2e001c01f81870b8600143568547234a0a041f2800b04d6083a012c053016a03a41aa859d050a08bc0c3848702ba00142528169233e07ec35685370a8218c413c827f098203b4388803d00160b5a00cc013090e00fc0c380050a26190413c8281073600942528033003200f44fb812b0016064c2a38c368067014c0098187090e190413c8281004a05a4252839b032e007428992610bce09fc096859d000e08bc05a815d0056031c08d803300fe457401cc06b11f500ce2c380052bbe5dd4ae583772ee20db40fd830f01861c441d186f917aa002c7b0826b028a29ba012c39b025a144c029822f016a121c01f8005095606dc01281750072151c095801900062fa4041401d80a602d40c3859d090e057410b80750012055cbb3817d0052019401d80e48027001c0c3859d090e161c00280130c8209e41cd858700a602d40bc823b21c63dbc07b82990065004e86c8053016a09b40778157218e0b448044007a0a6014c11780b5090e00fc0c3800702ea05a4255801d0c4e120c13c828104fe004c1cd810b004a00e42a3812b0032020c00181772bbd00e600280390016064c5b8403982c60292012d5d32eea021a009c053016a05e42ce85871fae) (q (ReplayFast.packedGroup 6 0x3c00f815d2b16278c143806501621c6c1ab86af0d660cac10e81b7007100c60018013051a107c0078823003e04544f1816f0252270c018806b049a514cb9f821c8067000cac58bc4804b000c0098001052a007c428841f0532003c0f98025216243340eb94531fb200c61e783c31385009600980250002007c04a8850804b004c146800f1046007c37c8053016a05e4000808f004a16640a681c30f3648a499240258006013c867400f8006007c009828d004a4434b25800d002e00ec0078721016a08bc000808d29765f2c018904f052640ba018c001083e04da012c003003e1be40098001011e0014134841f052e009414890790b3601540a6814f00a616942b880b4804b000c31782970e1e007c42b8001003e004c047859b1b4e0364244841f0df20a3401295c91ed21b3c3a8803110d63d8c3d0885b00e900c67b486cf1eda112c08482552fae0184064402582ba2dfc2af866d2afa184425d80ad04c1007e37c8013006e00c4012801f000a09bc14b850300663db47b3804900e63d8c1fc80ce8093000c066403380060004009829120f641e48408fe10b2a1ca40a0852f1016200c40787f50e9a05fc36784d701cd007e0098031004a089c0098031004a0a340ae819703d600cc00f80170092514c8b883cf293a0f0c05992590dd20772024c00313c6062c032871b04221abcb6a40338006004c018802513c6065c0c5828d006e46840ae80b502b200cc03280b10e360844212832b03b606dc1dc81cd11bd00ce0018013006200944f1828d006e468438a829728a6513428f83cf07861a1c0c1821903b6097447f4025800600dc146872104d21224344918b233252ac1258024806300dc146807b2c960594012402386ea064200cc0370069004e0018023002600dc0188251099a00641eb81cb03aa07640c7824705a900660188013004600640018251000200dc158848b00f648b4100809f031e0c14378817903a600ec1ba8063033608fc15a8b3d2551006600184cd0062004c01b803300320bfc4e380031eca05740ed8155049604b47ad805d084900660018013006e00cc266803100460124864858f00a22e0cb6083bf00310146128825700a20dcc4e04051800600dc864825102ba08441218035219e074ca614049800613340a9889c8067000c71d8e332ff2369a018c0330062127c2518a5c8063004c0188037006a015a019c031002600dc37885c3002600dc3788031006621b433d867f006e1bc40248a6114c61cf45224049800600dc30a820d0496147c0c64033a76200c400980230db21b541bd8379009201442558611095605a4bb384ad006e0164bb38265280200cc05b4051a7622cc433686150c0212a4043823300b2079c02880170495016601b8033017202dc0e69234806709dc13c822b090a140c019405180060214593404980061b641bc837b0daa4ec400980370de2000401182b104520144598866d0c2a0124254808703b627140e680b528020674001907b20f23cfc37f806e80a3004c01b86f110da00c60018013004600c435386db00a201640348489040901a6001872107c608a40ed89cc80b3000c158848b119d014600186a7088e193cae784a3041100c60018013006e46840118031088e193c8ce818105620f3400c805100a6061c05a815909be016425184a103b622a465440598006193c0c08279013501460018013004600c4223919d079a0064158864f0092060401b91a10df20004028809b0c4e18f4413882f0fc61dcc9898f651e2e3d9caf385071ec604d47b640518946241a018c03711f9004e01180310026000c046800309160ac42d286f100c6015a009c0030062008c02c80130b4a018c01a805080c7000c8ce8721091212b2009c003002605cc03140138026073a02cc03100b2008a032c0030cf21a0c38d405980b20194009803480cf2cc48a88611095d019602c803500c7000c0e78129000613344e189c7046e107c04b4059800601441f18059011a169202cc00300b208dc04b841f120e270c52486db0372269a02cc003099a29c4523874314cd014600180510b4a015e02b8a5314a21cec524405780ae2a843a48a8480af1cf43a18a8280a3000c00981cf025201364e989c30e7a2742018c02303ea09440c9819104ae0f641ba83730062011c00184cd0b4a23cc04e859b012e032a023c003011900c6001808d000606441b9837504c616944ee868d22b20ed2014c19304c6057cb714027839a02d2012c0030e4246a4244862f0135008e0138a17004a280c3a18a110046282a012c027142e00940c88375140a284c39f8a11094a282a013c03f142212845024025806e009401a8a16804b000c01b8025141616548648729219d00965088023894a281200cc15b024a092a009c003006e051a007c3db0325001600080ff1ed60a4483f4003800a008c0008019004a05ac0b18f17001e3d9c286859d1ede000c01880130032040c01180fb025e166c20f885b15b61e6c1db87830bf50096011800301f6008c009800302060092002c0230006000400c812f000a0244013802901d661e43b7879f10b6438a014c023000a009c000801902c6401400790d50a1a1674871801300060064081802301f604bc2cd841f10b62b6c3ce83b709863412013c003003200a407c816300024c4c3b7879f0eda471c0178023025e) (ReplayFast.packedGroup 5 0x9e408f8484800b000c009800f002a00141468007221a592c0068017016a000404680290016057c08e8133110e09ac52880e1074a41ca005c0030026003c00a8005051a001cb25910d002e02d40468029016e122c0b881390016180c1f3828107121214b16851e8017000c00a800700260a34886808d002e02d400780052c9600a4245803f0b85001e0018013002a001c007800502de04a40238013001e005400280352036008c0264007832e004c1468015004a002c1168387050e062401a80070512120c00d92810169006e0018013002a00940058387051a065c1168189050e00d40078005014a001c144847d0166046c015804100361694885401b800605a40db85a50959001e009801500160e4c00780050042006c05a802d003e0644011837300fe000400388f701ea007200fc013001e005408b8603003d00b6096806b022e0dac1998b6a804b004c0078015000a0a34244862f0cb619b401680b5045e0092016c28d0042014c14480010102466c1c3828b011500960078013051a1224317865b0cda1974016803f052e04b400a80050246047cb2980a50d52064c00f400580060a3401b8019000a09a4244862f052e09bc32d865d0cda08c200cc001001a07fc07e8b32802b00c400a8013051a05740cb818b004a1b0c00c821106f20872012c013051a07ac019800f0b860054009828d004a52ac03c92430006004c1468015004a52ac36581eb006600c4411800f00b662846d383d3044e2e0c80d402580260a340f580330062208c0124031802a004c146800f006200e400d80330b860644035890e807300c400a8013051a003c0f58033043e01ac2e14031802a004c146803103d64ec411140318046006c0078013051a00cc436801500260a34ae9976c802b004c146800f03d600cc00a890510d90066361836f04210056001819700260a34411815d04a2006400a806b06e200dc108818f0002369c3418687044e0a6428f82971c8d00561288013051a07ac0cb815d24760da403c8191051200dc108847d1c76024c72586c900290066009828d03d600cc411800f002e00f410a803100320dd41d8860d11dd00ce01f840d22f100c60018013051a208c00b801906ea003c01288f701520ec4b4181b70c86240c80d4025800602d4007824b03a6072c0ed88f28033000c05a800f0322092c0e981cb0032076c03388f2803f170c007c02500260a34007801f0062208c795403182ba004c1468197001e07ac0198031000100ce001834d069e0cf40c481f72bca1c82018c003083e004c146800f1046007c018803903261c84a298297006604844e14039800604b40cb8013051a))) (q (ReplayFast.packedGroup 4 0x122c06a8003095100be0148149005e00a200ec015003a0034009403382ba05f2004c009026d001600290d88063001403e402f80124b4a016c0052175000e00185a4805700148634029800600148684027800a393a012c00521c9008e00290088043001486f401f800a420a00ec0050006434400a801d000a002400f805520a5007e00290c703be59040bc815b21be402405488e2803b000c002801d006e15b200ec01d282a0004025802f10a24b6a00ec00327d2412200ac00521c50026002800904d6007400f8f6f008e005486c401f80060014868808d001e057c86c839120110076002800904d6006c7b7848b2afd006e0018005002a023486c40158006001425b40098006001400580370ada002c20a801300f6002400a81a30036078c0f080b9016a03cc0b280170086443413b89d9000a000480490bb01ba420a00dc1790033000c002807b034643444689008802b0014001803721b2434480490c7050a133409e83f709ae13240298027168100260018005001601ec24581df02f200240f790d12012027c468803a8013000c00581df2466006426681f900f6122c000803730d612a400484610296466c040804504f2592c5bb8b79039213d455d4013800a3dba007c48b00762d32005c00520a5001e02980b5030e122c01d80a1013e) (q (ReplayFast.packedGroup 3 0xc05a40058002061a001c05300030074001800100220014989876d238e00ac9c1801e800b004c00281af000200a400e8077056252ec023910d002e09b40718263001100160058037000a000c01483f700550046001801100524e5c0154011a466004a001c001005e002c0108003006e0042001c4610442122c06a800303f2067c254848503de09e4b254021803a18d40108945002648cc0db8110802300bc02f801d00520014005824b03be009400980c5004605e431484990ed20504008402f803a00bc3cd8e1f26261e748e38035007248cc8cd92728073041c7b44035803a00bc3cd8e1f262606bc009800388c2) (ReplayFast.packedGroup 1 0x2002400280030052009c00d8013001e00ec016910d006609dc0b489d90032007c0058597001a001c00a80310b8e008a004c1790007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36948 : (runProg 6 (evenMask 217) (s36948,get4 s36948 0) p36948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h104 h108 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R (R Z7357 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z908,(R (R Z4800 u8 8) u72 72),Z908,Z908⟩,⟨(R u91 Z1580 91),Z5452,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2678,Z6390,Z2678,Z2678⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4023 u8 8) u72 72),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z189 u72 72)⟩,⟨(R u85 Z1083 85),(R (R Z4886 u8 8) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1899 101),Z5607,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2934 121),(R Z6704 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4432 u36 36),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1234,Z5041,Z1234,Z1234⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5789,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3173,Z6887,Z3173,Z3173⟩⟩,⟨⟨Z733,(R Z4696 u56 56),Z733,Z733⟩,⟨(R Z1469 u21 21),Z5326,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2432 u103 103),Z6006,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3412,Z7027,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7390 u119 119),(R u65 Z26 65)⟩,⟨Z933,(R (R Z4817 u8 8) u72 72),Z933,Z933⟩,⟨Z1628,Z5489,Z1628,Z1628⟩,⟨Z2697,Z6518,Z2697,Z2697⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4116,Z7654,(R (R Z296 u69 69) u72 72)⟩,⟨Z1115,(R (R Z4903 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u104 Z2049 104),(R Z5671 u36 36),(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨(R u57 Z2951 57),Z6742,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R Z4516 u36 36),Z654,Z654⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5089,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨(R Z3208 u128 128),(R Z6930 u119 119),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z770,(R (R Z4737 u8 8) u72 72),Z770,Z770⟩,⟨Z1507,Z5357,Z1507,Z1507⟩,⟨(R u104 Z2470 104),(R (R Z6061 u34 34) u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3475,Z7078,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3835,(R (R Z7434 u34 34) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1002,(R (R Z4846 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5510,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6555 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4244,(R (R Z7737 u34 34) u98 98),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1137,Z4946,Z1137,Z1137⟩,⟨Z2112,Z5737,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6794,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,(R Z4583 u36 36),Z680,Z680⟩,⟨(R u91 Z1381 91),Z5157,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R Z5848 u56 56),Z2367,Z2367⟩,⟨Z3271,Z6950,Z3271,Z3271⟩⟩,⟨⟨Z800,(R (R Z4755 u8 8) u72 72),Z800,Z800⟩,⟨Z1529,Z5383,Z1529,Z1529⟩,⟨Z2574,(R (R Z6129 u34 34) u98 98),Z2574,Z2574⟩,⟨Z3564,(R (R (R Z7136 u34 34) u98 98) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7485 u128 128),(R u65 Z129 65)⟩,⟨Z1032,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1032,Z1032⟩,⟨(R u104 Z1850 104),Z5572,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2824,Z6654,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z4328,(R (R (R Z7766 u34 34) u98 98) u119 119),(R u91 Z541 91)⟩,⟨(R u85 Z1186 85),(R Z5014 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2220 u108 108),(R Z5760 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3111 57),(R (R Z6843 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨(R u27 Z1400 27),Z5191,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2398,(R Z5870 u56 56),Z2398,Z2398⟩,⟨Z3353,Z6988,Z3353,Z3353⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4782 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1545,Z5411,Z1545,Z1545⟩,⟨(R Z2642 u119 119),(R (R Z6311 u34 34) u98 98),(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3620,(R (R Z7310 u34 34) u98 98),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R (R (R Z7361 u34 34) u98 98) u128 128),(R u1 Z9 1)⟩,⟨Z913,(R (R Z4805 u8 8) u72 72),Z913,Z913⟩,⟨(R u91 Z1590 91),Z5462,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2683,(R (R Z6454 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7556 u128 128),(R Z193 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5619,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2938 121),Z6715,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4448,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1242,(R Z5053 u56 56),Z1242,Z1242⟩,⟨(R u37 Z2291 37),Z5795,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3180,Z6895,Z3180,Z3180⟩⟩,⟨⟨Z752,(R Z4715 u56 56),Z752,Z752⟩,⟨(R u85 Z1482 85),Z5337,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2436 44),Z6014,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3418,(R Z7032 u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R Z7394 u128 128),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),(R (R Z4823 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z5494,Z1643,Z1643⟩,⟨(R u37 Z2703 37),(R (R Z6535 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z321 u8 8),Z4140,Z7675,(R Z321 u8 8)⟩,⟨(R u85 Z1125 85),Z4910,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),(R Z5709 u36 36),(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u121 Z2974 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4532,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1344,(R Z5098 u56 56),Z1344,Z1344⟩,⟨Z2348,Z5822,Z2348,Z2348⟩,⟨Z3219,Z6935,Z3219,Z3219⟩⟩,⟨⟨Z774,(R (R (R Z4741 u8 8) u36 36) u72 72),Z774,Z774⟩,⟨Z1511,Z5366,Z1511,Z1511⟩,⟨(R u57 Z2497 57),Z6066,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3493,(R Z7094 u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R (R Z7447 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z1012,(R (R Z4852 u8 8) u72 72),Z1012,Z1012⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5529,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2790,(R (R (R Z6562 u34 34) u98 98) u119 119),Z2790,Z2790⟩⟩,⟨⟨(R Z455 u74 74),Z4272,(R (R Z7754 u34 34) u98 98),(R Z455 u74 74)⟩,⟨Z1141,(R Z4962 u56 56),Z1141,Z1141⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5747 u56 56),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6801,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4596,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1385 91),Z5165,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,Z5852,Z2374,Z2374⟩,⟨Z3280,(R Z6957 u119 119),Z3280,Z3280⟩⟩,⟨⟨Z804,(R (R Z4760 u8 8) u72 72),Z804,Z804⟩,⟨Z1533,Z5391,Z1533,Z1533⟩,⟨Z2585,(R Z6166 u128 128),Z2585,Z2585⟩,⟨Z3577,Z7160,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3891,(R (R Z7502 u34 34) u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨Z1036,(R (R Z4870 u8 8) u72 72),Z1036,Z1036⟩,⟨(R (R Z1868 u98 98) u108 108),Z5579,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2831 u56 56),Z6662,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4352,Z7783,(R u91 Z550 91)⟩,⟨Z1202,Z5021,Z1202,Z1202⟩,⟨(R u44 Z2226 44),(R Z5765 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3136 121),(R (R (R Z6847 u34 34) u98 98) u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,Z4656,Z713,Z713⟩,⟨(R u91 Z1421 91),Z5215,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z5956,Z2406,Z2406⟩,⟨Z3372,(R (R Z6997 u34 34) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4787 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,(R Z5421 u36 36),Z1549,Z1549⟩,⟨Z2647,Z6334,Z2647,Z2647⟩,⟨Z3647,(R (R Z7333 u34 34) u98 98),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7368 u119 119),(R u1 Z16 1)⟩,⟨Z922,(R (R (R Z4809 u8 8) u56 56) u72 72),Z922,Z922⟩,⟨(R u91 Z1597 91),Z5473,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2687,(R Z6486 u119 119),Z2687,Z2687⟩⟩,⟨⟨Z247,Z4072,Z7640,Z247⟩,⟨Z1107,(R (R Z4895 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1941 101),Z5640,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2942 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z639,Z4468,Z639,Z639⟩,⟨(R Z1251 u72 72),Z5076,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2310 101),Z5799,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z6917,Z3194,Z3194⟩⟩,⟨⟨Z757,Z4724,Z757,Z757⟩,⟨Z1496,Z5344,Z1496,Z1496⟩,⟨(R u44 Z2442 44),(R Z6022 u119 119),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3445,Z7057,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3818,Z7405,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z973 91),(R (R Z4829 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z5500,Z1653,Z1653⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6547 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z326,(R Z4176 u56 56),(R (R Z7691 u34 34) u98 98),Z326⟩,⟨(R u85 Z1129 85),Z4920,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u57 Z2067 57),Z5718,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2978 121),(R Z6777 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4548,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1356 u74 74),Z5127,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2354 u38 38),(R Z5834 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6941,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨Z780,(R (R Z4746 u8 8) u72 72),Z780,Z780⟩,⟨Z1515,Z5371,Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z6086,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3512,Z7124,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R (R (R Z7451 u34 34) u98 98) u119 119),(R u1 Z101 1)⟩,⟨Z1021,(R (R Z4857 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,Z6578,Z2796,Z2796⟩⟩,⟨⟨(R u10 Z478 10),Z4288,(R (R (R Z7758 u34 34) u98 98) u128 128),(R u10 Z478 10)⟩,⟨Z1158,Z4985,Z1158,Z1158⟩,⟨(R (R Z2168 u74 74) u98 98),Z5751,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u44 Z3072 44),Z6823,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 Z688 10),Z4612,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1390 91),Z5177,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,Z5860,Z2379,Z2379⟩,⟨(R Z3290 u56 56),Z6973,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z810,(R (R Z4766 u8 8) u72 72),Z810,Z810⟩,⟨Z1537,Z5402,Z1537,Z1537⟩,⟨(R Z2591 u98 98),Z6272,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3602,(R Z7170 u119 119),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z175,(R (R Z3988 u8 8) u72 72),(R (R Z7512 u34 34) u98 98),Z175⟩,⟨Z1040,(R (R Z4875 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u37 Z1882 37),Z5591,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u104 Z2901 104),(R Z6672 u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u91 Z558 91),Z4368,(R (R Z7796 u119 119) u128 128),(R u91 Z558 91)⟩,⟨(R Z1223 u56 56),Z5027,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 Z2233 44),(R (R Z5775 u36 36) u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3143 121),Z6870,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4668,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1425 91),Z5304,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2412,Z5974,Z2412,Z2412⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4791 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2662,Z6354,Z2662,Z2662⟩,⟨Z3663,(R Z7342 u128 128),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7386 u119 119),(R u65 Z21 65)⟩,⟨Z929,(R (R Z4813 u8 8) u72 72),Z929,Z929⟩,⟨Z1620,Z5481,Z1620,Z1620⟩,⟨Z2692,(R (R Z6496 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨(R Z272 u38 38),Z4096,(R (R Z7648 u34 34) u98 98),(R Z272 u38 38)⟩,⟨Z1111,(R (R (R Z4899 u8 8) u56 56) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1972 37),Z5660,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2947 57),Z6728,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z644,(R Z4500 u56 56),Z644,Z644⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5083,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z5805,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3204,Z6923,Z3204,Z3204⟩⟩,⟨⟨Z761,(R (R Z4733 u8 8) u72 72),Z761,Z761⟩,⟨Z1503,Z5349,Z1503,Z1503⟩,⟨Z2451,Z6042,Z2451,Z2451⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3824,Z7428,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z982 91),(R (R Z4838 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1657 u128 128),Z5506,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6551 u34 34) u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4204,(R (R (R Z7695 u34 34) u98 98) u119 119),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1133,Z4935,Z1133,Z1133⟩,⟨(R u121 Z2100 121),Z5732,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2982 121),(R (R Z6783 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4564 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1377 27),(R Z5149 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2359,Z5844,Z2359,Z2359⟩,⟨Z3265,(R Z6945 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z790,(R (R Z4750 u8 8) u72 72),Z790,Z790⟩,⟨Z1519,(R Z5377 u36 36),Z1519,Z1519⟩,⟨Z2552,(R Z6098 u128 128),Z2552,Z2552⟩,⟨Z3547,(R (R Z7132 u34 34) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7475,(R u65 Z118 65)⟩,⟨Z1028,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1028,Z1028⟩,⟨(R Z1813 u103 103),(R Z5546 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2802,(R Z6594 u119 119),Z2802,Z2802⟩⟩,⟨⟨(R u10 Z483 10),Z4308,(R (R (R Z7762 u34 34) u98 98) u128 128),(R u10 Z483 10)⟩,⟨(R u85 Z1176 85),Z5003,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2207,(R Z5755 u36 36),Z2207,Z2207⟩,⟨(R (R Z3101 u108 108) u128 128),Z6835,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z699,Z4624,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5184,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2385,(R Z5865 u56 56),Z2385,Z2385⟩,⟨Z3331,Z6979,Z3331,Z3331⟩⟩,⟨⟨Z819,(R (R Z4776 u8 8) u72 72),Z819,Z819⟩,⟨Z1541,Z5407,Z1541,Z1541⟩,⟨Z2600,Z6296,Z2600,Z2600⟩,⟨Z3614,Z7301,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4008 u8 8) u72 72),(R (R Z7525 u34 34) u98 98),Z182⟩,⟨(R u85 Z1072 85),(R (R Z4880 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1890 101),Z5601,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2930 121),(R Z6688 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4416,(R (R Z7842 u119 119) u128 128),(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5032 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2242 44),(R (R Z5783 u36 36) u56 56),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3158,(R Z6877 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4680 u56 56),Z724,Z724⟩,⟨(R u91 Z1429 91),Z5320,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2421,(R (R Z5990 u34 34) u98 98),Z2421,Z2421⟩,⟨Z3385,(R Z7008 u128 128),Z3385,Z3385⟩⟩,⟨⟨Z898,(R (R (R Z4795 u8 8) u56 56) u72 72),Z898,Z898⟩,⟨(R u27 Z1566 27),Z5440,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6363 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3670,Z7349,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R (R Z7358 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z909,(R (R Z4802 u8 8) u72 72),Z909,Z909⟩,⟨(R u91 Z1584 91),Z5458,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2679,(R Z6394 u119 119),Z2679,Z2679⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4024 u8 8) u72 72),(R (R (R Z7530 u34 34) u98 98) u128 128),(R Z190 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4887 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R Z5608 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2935 121),(R Z6706 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4436,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1236,(R Z5043 u56 56),Z1236,Z1236⟩,⟨Z2276,Z5790,Z2276,Z2276⟩,⟨Z3174,Z6889,Z3174,Z3174⟩⟩,⟨⟨Z739,Z4700,Z739,Z739⟩,⟨Z1470,Z5327,Z1470,Z1470⟩,⟨(R Z2433 u103 103),Z6009,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3413,Z7028,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7391 u128 128),(R u65 Z27 65)⟩,⟨Z934,(R (R Z4819 u8 8) u72 72),Z934,Z934⟩,⟨Z1629,(R Z5490 u56 56),Z1629,Z1629⟩,⟨Z2698,(R Z6526 u119 119),Z2698,Z2698⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4120,Z7656,(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z4904,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 Z2051 104),Z5691,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u57 Z2953 57),Z6743,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z660,Z4520,Z660,Z660⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z2341,Z5818,Z2341,Z2341⟩,⟨Z3209,(R Z6931 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z771,(R (R Z4738 u8 8) u72 72),Z771,Z771⟩,⟨Z1508,Z5360,Z1508,Z1508⟩,⟨(R u104 Z2476 104),(R (R Z6062 u34 34) u98 98),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3488,Z7083,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7438,Z88⟩,⟨Z1005,(R (R Z4847 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5518,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2780,(R (R Z6556 u34 34) u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z417 1),Z4248,(R (R Z7738 u34 34) u98 98),(R u1 Z417 1)⟩,⟨Z1138,Z4951,Z1138,Z1138⟩,⟨Z2117,Z5741,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6795,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,(R Z4584 u36 36),Z681,Z681⟩,⟨(R u91 Z1382 91),Z5158,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R Z5849 u56 56),Z2368,Z2368⟩,⟨Z3274,Z6953,Z3274,Z3274⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4757 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1530,Z5384,Z1530,Z1530⟩,⟨Z2578,(R (R Z6130 u34 34) u98 98),Z2578,Z2578⟩,⟨Z3568,Z7139,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z139,Z3886,(R Z7487 u128 128),Z139⟩,⟨Z1033,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1033,Z1033⟩,⟨(R u104 Z1851 104),Z5574,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2827 u56 56),Z6658,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4332 u36 36),(R (R (R Z7767 u34 34) u98 98) u128 128),(R u91 Z544 91)⟩,⟨(R u85 Z1188 85),(R (R Z5017 u36 36) u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2221 u108 108),(R Z5761 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3112 57),(R (R Z6844 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z707,Z4645,Z707,Z707⟩,⟨(R u27 Z1401 27),Z5192,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z5871 u56 56),Z2401,Z2401⟩,⟨Z3355,(R (R Z6992 u34 34) u98 98),Z3355,Z3355⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4783 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1546,(R Z5412 u56 56),Z1546,Z1546⟩,⟨Z2644,(R (R Z6312 u34 34) u98 98),Z2644,Z2644⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3747,Z7365,(R u1 Z10 1)⟩,⟨Z918,(R (R Z4806 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1591 91),Z5463,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2684,(R (R Z6455 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4040 u8 8) u72 72),(R Z7560 u128 128),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4891 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5632,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2939 121),Z6716,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4456 u56 56),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1245,Z5056,Z1245,Z1245⟩,⟨(R u37 Z2296 37),Z5796,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3181,Z6896,Z3181,Z3181⟩⟩,⟨⟨Z753,(R Z4716 u56 56),Z753,Z753⟩,⟨Z1483,Z5338,Z1483,Z1483⟩,⟨Z2438,Z6015,Z2438,Z2438⟩,⟨Z3420,(R Z7033 u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3814,(R (R Z7397 u119 119) u128 128),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z964 91),(R (R Z4825 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,Z5496,Z1644,Z1644⟩,⟨(R u101 Z2732 101),(R (R Z6536 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z4148,Z7678,(R Z322 u8 8)⟩,⟨(R u85 Z1126 85),(R Z4911 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u103 103) 104),(R Z5710 u36 36),(R u104 (R (R Z2060 u72 72) u103 103) 104),(R u104 (R (R Z2060 u72 72) u103 103) 104)⟩,⟨(R u121 Z2975 121),Z6774,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4536,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1348,Z5115,Z1348,Z1348⟩,⟨(R Z2350 u38 38),Z5829,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3225,(R (R Z6936 u34 34) u98 98),Z3225,Z3225⟩⟩,⟨⟨Z775,(R (R Z4742 u8 8) u72 72),Z775,Z775⟩,⟨Z1512,Z5367,Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6080,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3495,(R (R Z7108 u34 34) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R (R Z7448 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1013,(R (R Z4854 u8 8) u72 72),Z1013,Z1013⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2792,(R (R (R Z6564 u34 34) u98 98) u119 119),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z471 10),(R Z4276 u36 36),(R (R Z7755 u34 34) u98 98),(R u10 Z471 10)⟩,⟨Z1147,Z4963,Z1147,Z1147⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5748 u56 56),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3052,Z6803,Z3052,Z3052⟩⟩,⟨⟨Z685,Z4600,Z685,Z685⟩,⟨(R u91 Z1387 91),(R Z5168 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,(R Z5853 u56 56),Z2376,Z2376⟩,⟨Z3283,(R Z6958 u128 128),Z3283,Z3283⟩⟩,⟨⟨Z806,(R (R Z4761 u8 8) u72 72),Z806,Z806⟩,⟨Z1534,Z5397,Z1534,Z1534⟩,⟨(R Z2588 u98 98),Z6238,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3589,(R Z7161 u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3892,Z7506,(R (R Z164 u8 8) u36 36)⟩,⟨Z1037,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1879 37),Z5584,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,Z6663,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z554 91),(R Z4356 u56 56),(R Z7786 u128 128),(R u91 Z554 91)⟩,⟨Z1203,Z5022,Z1203,Z1203⟩,⟨(R u44 Z2227 44),(R Z5767 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3137 121),Z6850,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,(R Z4660 u56 56),Z717,Z717⟩,⟨(R u91 Z1422 91),Z5221,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,Z5966,Z2407,Z2407⟩,⟨Z3373,(R (R Z6998 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4788 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,Z5423,Z1550,Z1550⟩,⟨Z2649,Z6338,Z2649,Z2649⟩,⟨Z3649,Z7334,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7369 u128 128),(R u1 Z17 1)⟩,⟨Z924,(R (R Z4810 u8 8) u72 72),Z924,Z924⟩,⟨(R u91 Z1598 91),Z5474,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2688,(R (R Z6493 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4080,(R (R Z7643 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,(R (R Z4896 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1969 37),Z5641,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),Z6722,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,Z4472,Z640,Z640⟩,⟨(R Z1252 u72 72),Z5077,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2311 101),Z5800,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3201,Z6918,Z3201,Z3201⟩⟩,⟨⟨Z758,Z4727,Z758,Z758⟩,⟨Z1500,Z5345,Z1500,Z1500⟩,⟨Z2445,(R Z6026 u128 128),Z2445,Z2445⟩,⟨Z3446,(R (R Z7058 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,Z7406,(R u1 Z38 1)⟩,⟨(R u91 Z977 91),(R (R Z4833 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1654 u128 128),Z5502,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6548 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z343,Z4180,(R (R Z7692 u34 34) u98 98),Z343⟩,⟨(R u85 Z1130 85),Z4921,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u57 Z2076 57),(R Z5721 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2979 121),(R Z6778 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z673,Z4552,Z673,Z673⟩,⟨(R Z1357 u74 74),(R Z5144 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2355 u38 38),Z5840,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6942,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z781,(R (R (R Z4747 u8 8) u56 56) u72 72),Z781,Z781⟩,⟨Z1516,Z5372,Z1516,Z1516⟩,⟨Z2537,Z6088,Z2537,Z2537⟩,⟨Z3515,(R Z7126 u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R (R (R Z7452 u34 34) u98 98) u128 128),(R u65 Z115 65)⟩,⟨Z1025,(R (R Z4858 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1799,(R Z5542 u36 36),Z1799,Z1799⟩,⟨Z2797,Z6580,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z480 10),Z4292,(R (R Z7759 u34 34) u98 98),(R u10 Z480 10)⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5752,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z3074,Z6825,Z3074,Z3074⟩⟩,⟨⟨(R u10 Z689 10),Z4616,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1391 91),Z5178,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2380,Z5861,Z2380,Z2380⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z813,(R (R Z4767 u8 8) u72 72),Z813,Z813⟩,⟨Z1538,Z5403,Z1538,Z1538⟩,⟨(R Z2592 u98 98),Z6276,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3603,(R Z7171 u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z176,(R (R Z3992 u8 8) u72 72),Z7516,Z176⟩,⟨Z1041,(R (R Z4876 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u37 Z1883 37),Z5592,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u104 Z2904 104),Z6674,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z565,Z4380,Z7833,Z565⟩,⟨(R (R Z1224 u8 8) u56 56),Z5028,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2235 44),(R Z5776 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3144 121),(R Z6872 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z721,Z4669,Z721,Z721⟩,⟨(R u91 Z1426 91),Z5314,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,Z5975,Z2414,Z2414⟩,⟨Z3380,Z7004,Z3380,Z3380⟩⟩,⟨⟨Z883,(R (R Z4792 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1554 27),Z5432,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6358,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3665,(R (R Z7343 u34 34) u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R Z7387 u128 128),(R u65 Z22 65)⟩,⟨Z930,(R (R Z4814 u8 8) u72 72),Z930,Z930⟩,⟨Z1621,Z5485,Z1621,Z1621⟩,⟨Z2693,Z6498,Z2693,Z2693⟩⟩,⟨⟨Z290,Z4100,(R (R Z7649 u34 34) u98 98),Z290⟩,⟨Z1112,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1973 37),Z5661,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2948 57),(R Z6730 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z645,Z4504,Z645,Z645⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5084 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R Z5811 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3205 u128 128),Z6926,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z764,(R (R Z4734 u8 8) u72 72),Z764,Z764⟩,⟨Z1504,Z5350,Z1504,Z1504⟩,⟨(R u44 Z2454 44),Z6046,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3470,Z7065,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7429,(R u65 Z62 65)⟩,⟨Z989,(R (R Z4840 u8 8) u72 72),Z989,Z989⟩,⟨(R Z1658 u128 128),Z5507,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6552 u34 34) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4212,(R (R (R Z7696 u34 34) u98 98) u128 128),(R (R Z352 u69 69) u103 103)⟩,⟨Z1134,Z4937,Z1134,Z1134⟩,⟨(R u121 Z2102 121),(R Z5734 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2998,Z6787,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z677 10),(R Z4568 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1378 91),(R Z5150 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,Z5845,Z2361,Z2361⟩,⟨Z3267,Z6947,Z3267,Z3267⟩⟩,⟨⟨Z793,(R (R Z4751 u8 8) u72 72),Z793,Z793⟩,⟨Z1526,(R (R Z5378 u36 36) u56 56),Z1526,Z1526⟩,⟨Z2554,Z6112,Z2554,Z2554⟩,⟨Z3550,(R (R Z7133 u34 34) u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,Z7476,(R u65 Z125 65)⟩,⟨Z1029,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨(R Z1814 u103 103),(R Z5548 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2803,(R Z6596 u119 119),Z2803,Z2803⟩⟩,⟨⟨(R u10 Z484 10),Z4312,(R (R Z7763 u34 34) u98 98),(R u10 Z484 10)⟩,⟨(R u85 Z1177 85),Z5005,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2214,(R (R Z5757 u36 36) u56 56),Z2214,Z2214⟩,⟨(R Z3102 u108 108),(R Z6837 u119 119),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z700,Z4628,Z700,Z700⟩,⟨(R u27 Z1396 27),(R Z5187 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,Z5866,Z2388,Z2388⟩,⟨Z3341,(R (R Z6982 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨Z822,(R (R Z4777 u8 8) u72 72),Z822,Z822⟩,⟨Z1542,(R Z5408 u56 56),Z1542,Z1542⟩,⟨Z2618,Z6306,Z2618,Z2618⟩,⟨Z3615,Z7303,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z183,(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z7526 u34 34) u98 98),Z183⟩,⟨(R u85 Z1077 85),(R (R Z4882 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1891 101),Z5603,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2931 121),Z6690,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4420,(R (R Z7848 u119 119) u128 128),(R u44 Z583 44)⟩,⟨Z1228,Z5033,Z1228,Z1228⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5784 u36 36) u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3160,Z6878,Z3160,Z3160⟩⟩,⟨⟨Z726,Z4684,Z726,Z726⟩,⟨(R u91 Z1430 91),Z5321,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2424,(R (R Z5991 u34 34) u98 98),Z2424,Z2424⟩,⟨Z3386,Z7023,Z3386,Z3386⟩⟩,⟨⟨Z901,(R (R Z4796 u8 8) u72 72),Z901,Z901⟩,⟨(R u27 Z1570 27),Z5441,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2674,(R (R Z6364 u34 34) u98 98),Z2674,Z2674⟩,⟨Z3725,(R Z7351 u119 119),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R (R Z7359 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z910,(R (R (R Z4803 u8 8) u36 36) u72 72),Z910,Z910⟩,⟨(R u91 Z1585 91),(R Z5460 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2680,(R Z6398 u128 128),Z2680,Z2680⟩⟩,⟨⟨Z191,(R (R Z4028 u8 8) u72 72),Z7552,Z191⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4888 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z5617,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z6710 u119 119) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4440,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1238,(R Z5047 u56 56),Z1238,Z1238⟩,⟨(R u37 Z2278 37),Z5793,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3175,(R (R Z6891 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z740,Z4704,Z740,Z740⟩,⟨(R u85 Z1475 85),Z5329,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2434 u103 103),Z6011,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3415,(R Z7029 u119 119),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7392,(R u65 Z31 65)⟩,⟨Z935,(R (R Z4821 u8 8) u72 72),Z935,Z935⟩,⟨Z1635,Z5491,Z1635,Z1635⟩,⟨Z2699,(R (R Z6533 u34 34) u98 98),Z2699,Z2699⟩⟩,⟨⟨(R Z298 u69 69),Z4128,Z7673,(R Z298 u69 69)⟩,⟨(R u85 Z1123 85),Z4907,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 Z2054 104),Z5696,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u57 Z2955 57),Z6765,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4524,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1324 10),Z5091,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2342,(R Z5819 u56 56),Z2342,Z2342⟩,⟨(R Z3210 u128 128),Z6932,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z772,(R (R Z4739 u8 8) u72 72),Z772,Z772⟩,⟨Z1509,Z5361,Z1509,Z1509⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z6063 u34 34) u98 98),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3489,(R (R Z7085 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3841,Z7440,(R u1 Z89 1)⟩,⟨Z1008,(R (R (R Z4849 u8 8) u36 36) u72 72),Z1008,Z1008⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5519,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2781,(R (R Z6558 u34 34) u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z443 65),Z4256,(R (R (R Z7739 u34 34) u98 98) u119 119),(R u65 Z443 65)⟩,⟨Z1139,Z4957,Z1139,Z1139⟩,⟨(R u44 Z2118 44),Z5744,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6796 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4588 u36 36),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1383 91),Z5159,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2369,Z5850,Z2369,Z2369⟩,⟨Z3276,Z6954,Z3276,Z3276⟩⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1531,(R Z5386 u56 56),Z1531,Z1531⟩,⟨Z2580,(R (R Z6131 u34 34) u98 98),Z2580,Z2580⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3887,(R (R Z7488 u119 119) u128 128),Z141⟩,⟨Z1034,(R (R Z4868 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1854,Z5576,Z1854,Z1854⟩,⟨(R Z2829 u56 56),Z6660,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4344,(R (R (R (R Z7768 u34 34) u98 98) u119 119) u128 128),(R u91 Z546 91)⟩,⟨(R Z1199 u119 119),(R Z5018 u36 36),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2222,(R Z5762 u36 36),Z2222,Z2222⟩,⟨(R u57 Z3118 57),(R (R Z6845 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨(R u27 Z1402 27),Z5208,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,Z5872,Z2403,Z2403⟩,⟨Z3357,(R (R Z6995 u34 34) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4784 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1547,Z5415,Z1547,Z1547⟩,⟨(R Z2645 u119 119),Z6316,(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3644,Z7315,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3749,Z7366,(R u1 Z11 1)⟩,⟨Z920,(R (R Z4807 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1592 91),(R Z5464 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2685,(R (R Z6456 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4044 u8 8) u72 72),(R Z7565 u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R (R Z4893 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1939 101),Z5633,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2940 121),Z6717,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R Z1248 u72 72),Z5073,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2304 101),Z5797,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3192,Z6897,Z3192,Z3192⟩⟩,⟨⟨Z754,(R Z4720 u56 56),Z754,Z754⟩,⟨(R u85 Z1487 85),Z5340,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2439,Z6016,Z2439,Z2439⟩,⟨Z3441,(R Z7035 u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7400,Z35⟩,⟨(R u91 Z967 91),(R (R Z4826 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1646,Z5497,Z1646,Z1646⟩,⟨(R u101 Z2734 101),(R (R Z6545 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z4155,Z7682,(R Z323 u8 8)⟩,⟨(R u85 Z1127 85),Z4912,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),(R Z5711 u36 36),(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u121 Z2976 121),Z6775,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4540 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1354 u74 74),Z5116,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2351 u38 38),Z5830,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3233,Z6937,Z3233,Z3233⟩⟩,⟨⟨Z776,(R (R Z4744 u8 8) u72 72),Z776,Z776⟩,⟨Z1513,Z5368,Z1513,Z1513⟩,⟨(R u121 Z2519 121),Z6082,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3496,(R (R Z7118 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R (R Z7449 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z1015,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1015,Z1015⟩,⟨(R Z1786 u36 36),Z5536,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2793,(R (R (R Z6566 u34 34) u98 98) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u10 Z472 10),Z4280,(R (R Z7756 u34 34) u98 98),(R u10 Z472 10)⟩,⟨Z1148,(R Z4975 u56 56),Z1148,Z1148⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5749 u56 56),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u44 Z3066 44),(R Z6805 u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z686,(R Z4607 u56 56),Z686,Z686⟩,⟨(R u91 Z1388 91),Z5175,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,Z5854,Z2377,Z2377⟩,⟨(R Z3285 u56 56),Z6971,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z807,(R (R (R Z4764 u8 8) u56 56) u72 72),Z807,Z807⟩,⟨Z1535,Z5400,Z1535,Z1535⟩,⟨Z2589,(R (R Z6254 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3591,(R Z7162 u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z3976 u8 8) u72 72),Z7507,(R Z165 u36 36)⟩,⟨Z1038,(R (R Z4873 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1880 37),Z5587,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u104 Z2897 104),Z6664,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u91 Z555 91),Z4360,(R Z7793 u128 128),(R u91 Z555 91)⟩,⟨Z1206,Z5023,Z1206,Z1206⟩,⟨(R u44 Z2229 44),(R Z5771 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3138 121),Z6852,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4664,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1423 91),(R Z5268 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,Z5968,Z2409,Z2409⟩,⟨Z3375,(R (R (R Z6999 u34 34) u98 98) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1551,Z5424,Z1551,Z1551⟩,⟨Z2651,Z6340,Z2651,Z2651⟩,⟨Z3651,Z7338,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z7384,(R u1 Z18 1)⟩,⟨Z925,(R (R Z4811 u8 8) u72 72),Z925,Z925⟩,⟨Z1606,Z5475,Z1606,Z1606⟩,⟨Z2690,(R (R Z6494 u34 34) u98 98),Z2690,Z2690⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4084 u36 36),(R (R Z7646 u34 34) u98 98),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,(R (R Z4897 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1970 37),Z5642,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2944 121),Z6726,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,Z4480,Z642,Z642⟩,⟨(R Z1253 u72 72),(R Z5078 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2313 101),(R Z5803 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3202,Z6921,Z3202,Z3202⟩⟩,⟨⟨Z759,Z4728,Z759,Z759⟩,⟨Z1501,Z5346,Z1501,Z1501⟩,⟨(R u44 Z2447 44),Z6038,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3447,Z7062,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3822,(R Z7410 u128 128),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z979 91),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1655 u128 128),(R Z5504 u56 56),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2753,(R (R Z6549 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z4184,(R (R Z7693 u34 34) u98 98),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1131 85),Z4922,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2093 121),Z5727,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2980 121),Z6779,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z674,(R Z4556 u36 36),Z674,Z674⟩,⟨(R Z1358 u74 74),Z5146,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2356,Z5841,Z2356,Z2356⟩,⟨(R Z3260 u128 128),Z6943,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z787,(R (R Z4748 u8 8) u72 72),Z787,Z787⟩,⟨Z1517,(R Z5373 u36 36),Z1517,Z1517⟩,⟨Z2541,Z6090,Z2541,Z2541⟩,⟨Z3545,(R (R Z7128 u34 34) u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7455,(R u65 Z116 65)⟩,⟨Z1026,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1026,Z1026⟩,⟨Z1811,(R Z5544 u36 36),Z1811,Z1811⟩,⟨Z2800,Z6586,Z2800,Z2800⟩⟩,⟨⟨(R u10 Z481 10),(R Z4300 u56 56),(R (R Z7760 u34 34) u98 98),(R u10 Z481 10)⟩,⟨Z1168,Z4993,Z1168,Z1168⟩,⟨Z2170,(R Z5753 u36 36),Z2170,Z2170⟩,⟨(R (R Z3099 u108 108) u128 128),Z6826,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u10 Z690 10),Z4620,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1392 91),(R Z5179 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2381,Z5862,Z2381,Z2381⟩,⟨Z3321,Z6977,Z3321,Z3321⟩⟩,⟨⟨Z815,(R (R Z4773 u8 8) u72 72),Z815,Z815⟩,⟨Z1539,(R Z5404 u56 56),Z1539,Z1539⟩,⟨(R Z2593 u98 98),Z6282,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3604,Z7296,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z177,(R (R Z3996 u8 8) u72 72),Z7519,Z177⟩,⟨(R u85 Z1069 85),(R (R Z4878 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1885 37),Z5596,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2907 u119 119) u128 128),Z6678,(R (R Z2907 u119 119) u128 128),(R (R Z2907 u119 119) u128 128)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4408 u56 56),(R Z7835 u119 119),(R u10 Z576 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5029,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2236 44),(R (R Z5779 u36 36) u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3150 121),Z6874,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4671,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5317 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,Z5986,Z2415,Z2415⟩,⟨Z3382,Z7006,Z3382,Z3382⟩⟩,⟨⟨Z894,(R (R Z4793 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1560 27),(R Z5433 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6361 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3666,Z7344,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7388,(R u65 Z23 65)⟩,⟨Z931,(R (R Z4815 u8 8) u72 72),Z931,Z931⟩,⟨Z1622,Z5487,Z1622,Z1622⟩,⟨Z2695,Z6510,Z2695,Z2695⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4108 u56 56),(R (R (R Z7650 u34 34) u98 98) u119 119),(R (R Z294 u69 69) u72 72)⟩,⟨Z1113,(R (R Z4901 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1974 37),Z5662,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2949 57),Z6732,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,Z4508,Z647,Z647⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5085,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R Z5812 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3206 u128 128),Z6928,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z765,(R (R Z4735 u8 8) u72 72),Z765,Z765⟩,⟨Z1505,Z5351,Z1505,Z1505⟩,⟨(R u104 Z2463 104),Z6056,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3471,(R (R Z7072 u34 34) u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7430,(R u65 Z64 65)⟩,⟨Z996,(R (R Z4842 u8 8) u72 72),Z996,Z996⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6553 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z4220,(R (R Z7735 u34 34) u98 98),Z406⟩,⟨Z1135,Z4943,Z1135,Z1135⟩,⟨(R u121 Z2106 121),Z5735,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6789,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4576 u36 36) u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1379 91),(R Z5152 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2362,Z5846,Z2362,Z2362⟩,⟨Z3268,Z6948,Z3268,Z3268⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4752 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1527,(R Z5379 u36 36),Z1527,Z1527⟩,⟨(R Z2565 u34 34),Z6114,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3551,(R (R Z7134 u34 34) u98 98),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R Z7478 u128 128),(R u65 Z126 65)⟩,⟨Z1030,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z1030,Z1030⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨Z2804,(R Z6598 u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u10 Z485 10),Z4316,(R (R (R Z7764 u34 34) u98 98) u119 119),(R u10 Z485 10)⟩,⟨Z1180,(R Z5008 u56 56),Z1180,Z1180⟩,⟨(R Z2217 u108 108),(R Z5758 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6839 u34 34) u98 98),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z701,(R Z4636 u56 56),Z701,Z701⟩,⟨(R u27 Z1398 27),(R Z5189 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2389,Z5867,Z2389,Z2389⟩,⟨Z3351,Z6983,Z3351,Z3351⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4778 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1543,Z5409,Z1543,Z1543⟩,⟨Z2623,(R (R Z6309 u34 34) u98 98),Z2623,Z2623⟩,⟨Z3616,Z7308,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4016 u8 8) u72 72),(R (R Z7527 u34 34) u98 98),Z187⟩,⟨(R u85 Z1079 85),(R (R Z4884 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1892 101),Z5605,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2932 121),(R Z6698 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z596,Z4424,Z596,Z596⟩,⟨Z1231,(R Z5038 u56 56),Z1231,Z1231⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5785 u36 36) u56 56),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3166,(R Z6882 u128 128),Z3166,Z3166⟩⟩,⟨⟨Z728,Z4688,Z728,Z728⟩,⟨Z1446,Z5322,Z1446,Z1446⟩,⟨(R Z2429 u103 103),(R (R Z5992 u34 34) u98 98),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩,⟨⟨Z905,(R (R Z4797 u8 8) u72 72),Z905,Z905⟩,⟨(R u27 Z1571 27),Z5442,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2676,Z6366,Z2676,Z2676⟩,⟨Z3726,(R (R Z7353 u34 34) u98 98),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R (R (R Z7360 u34 34) u98 98) u119 119),(R u1 Z7 1)⟩,⟨Z911,(R (R Z4804 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1586 91),Z5461,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2682,(R (R Z6453 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4032 u8 8) u72 72),Z7554,(R Z192 u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4889 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5618,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z2937 121),Z6713,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4444,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1240,(R Z5051 u56 56),Z1240,Z1240⟩,⟨(R u37 Z2285 37),Z5794,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,Z6892,Z3178,Z3178⟩⟩,⟨⟨Z751,(R Z4712 u56 56),Z751,Z751⟩,⟨(R u85 Z1481 85),Z5334,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2435,Z6013,Z2435,Z2435⟩,⟨Z3417,(R Z7030 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R Z7393 u119 119),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1640,Z5493,Z1640,Z1640⟩,⟨Z2700,(R (R Z6534 u34 34) u98 98),Z2700,Z2700⟩⟩,⟨⟨Z300,Z4132,Z7674,Z300⟩,⟨(R u85 Z1124 85),Z4908,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R Z2058 u103 103) 104),(R Z5708 u36 36),(R u104 (R Z2058 u103 103) 104),(R u104 (R Z2058 u103 103) 104)⟩,⟨(R u121 Z2973 121),Z6768,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4528,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1329,Z5096,Z1329,Z1329⟩,⟨Z2345,Z5820,Z2345,Z2345⟩,⟨Z3211,Z6934,Z3211,Z3211⟩⟩,⟨⟨Z773,(R (R Z4740 u8 8) u72 72),Z773,Z773⟩,⟨Z1510,Z5364,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R (R Z6064 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3491,Z7089,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R (R Z7444 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1011,(R (R Z4850 u8 8) u72 72),Z1011,Z1011⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5521,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,(R (R Z6560 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z450 65),Z4264,(R (R (R Z7740 u34 34) u98 98) u128 128),(R u65 Z450 65)⟩,⟨Z1140,Z4958,Z1140,Z1140⟩,⟨(R u44 Z2129 44),Z5746,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6800,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4592,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1384 91),Z5162,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,Z5851,Z2371,Z2371⟩,⟨Z3277,Z6956,Z3277,Z3277⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4759 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1532,Z5389,Z1532,Z1532⟩,⟨Z2582,(R (R Z6132 u34 34) u98 98),Z2582,Z2582⟩,⟨Z3574,Z7159,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3888,Z7501,(R Z162 u8 8)⟩,⟨Z1035,(R (R Z4869 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u104 Z1863 104),Z5578,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2830 u56 56),Z6661,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4348,Z7782,(R u91 Z548 91)⟩,⟨Z1201,(R Z5020 u36 36),Z1201,Z1201⟩,⟨(R u44 Z2224 44),(R Z5763 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z3132 121),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z4652,Z712,Z712⟩,⟨(R u27 Z1403 27),Z5214,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,Z5954,Z2404,Z2404⟩,⟨Z3359,(R (R Z6996 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z830,(R (R Z4786 u8 8) u72 72),Z830,Z830⟩,⟨Z1548,Z5417,Z1548,Z1548⟩,⟨(R Z2646 u119 119),Z6332,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3645,Z7332,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,Z7367,(R u1 Z15 1)⟩,⟨Z921,(R (R Z4808 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1596 91),(R Z5468 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2686,Z6482,Z2686,Z2686⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4060,(R (R Z7633 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1940 101),Z5636,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2941 121),Z6719,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R Z1250 u72 72),Z5075,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2307 101),(R Z5798 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3193,(R Z6900 u128 128),Z3193,Z3193⟩⟩,⟨⟨Z755,Z4723,Z755,Z755⟩,⟨(R u85 Z1493 85),Z5341,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2441 44),Z6018,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3443,(R (R Z7036 u119 119) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R (R Z7401 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z5498,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6546 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z324 u8 8),Z4164,(R (R Z7688 u34 34) u98 98),(R Z324 u8 8)⟩,⟨(R u85 Z1128 85),Z4914,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R Z5714 u36 36),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,⟨(R u121 Z2977 121),Z6776,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z671,Z4544,Z671,Z671⟩,⟨Z1355,Z5119,Z1355,Z1355⟩,⟨(R Z2353 u38 38),Z5831,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3234,Z6940,Z3234,Z3234⟩⟩,⟨⟨Z777,(R (R Z4745 u8 8) u72 72),Z777,Z777⟩,⟨Z1514,Z5370,Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z6084,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3508,Z7122,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R (R Z7450 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z1018,(R (R Z4856 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1787 u36 36),Z5537,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2794,(R (R (R Z6568 u34 34) u98 98) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u10 Z475 10),Z4284,(R (R (R Z7757 u34 34) u98 98) u119 119),(R u10 Z475 10)⟩,⟨Z1155,Z4982,Z1155,Z1155⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5750,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u44 Z3069 44),(R (R Z6819 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z687,(R Z4608 u56 56),Z687,Z687⟩,⟨(R u91 Z1389 91),Z5176,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2378,(R Z5857 u56 56),Z2378,Z2378⟩,⟨(R Z3288 u56 56),(R (R Z6972 u34 34) u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z809,(R (R Z4765 u8 8) u72 72),Z809,Z809⟩,⟨Z1536,Z5401,Z1536,Z1536⟩,⟨(R Z2590 u98 98),(R (R Z6256 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z3980 u8 8) u72 72),Z7509,(R (R Z167 u8 8) u36 36)⟩,⟨Z1039,(R (R Z4874 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u37 Z1881 37),Z5589,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2898,(R Z6666 u119 119),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z557 91),Z4364,(R Z7795 u128 128),(R u91 Z557 91)⟩,⟨Z1212,Z5026,Z1212,Z1212⟩,⟨(R u44 Z2230 44),(R Z5774 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3142 121),Z6853,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4667,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1424 91),Z5297,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2411,Z5973,Z2411,Z2411⟩,⟨Z3376,(R (R (R Z7000 u34 34) u98 98) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4790 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1552,Z5425,Z1552,Z1552⟩,⟨Z2656,(R Z6344 u119 119),Z2656,Z2656⟩,⟨Z3661,Z7339,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,Z7385,(R u65 Z19 65)⟩,⟨Z928,(R (R Z4812 u8 8) u72 72),Z928,Z928⟩,⟨Z1614,Z5478,Z1614,Z1614⟩,⟨Z2691,(R (R Z6495 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4088,(R (R Z7647 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨Z1110,(R (R (R Z4898 u8 8) u56 56) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1971 37),Z5656,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),Z6727,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,Z4488,Z643,Z643⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5082,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),Z5804,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3203,(R (R Z6922 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z760,Z4732,Z760,Z760⟩,⟨Z1502,(R Z5348 u56 56),Z1502,Z1502⟩,⟨(R u44 Z2448 44),Z6040,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3449,Z7063,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7424 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),(R (R Z4836 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1656 u128 128),(R Z5505 u56 56),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2771,(R (R Z6550 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4188,(R (R Z7694 u34 34) u98 98),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1132,Z4930,Z1132,Z1132⟩,⟨(R u121 Z2096 121),(R Z5728 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2981 121),Z6781,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,(R Z4560 u36 36),Z675,Z675⟩,⟨(R u27 Z1364 27),(R Z5148 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2358,Z5842,Z2358,Z2358⟩,⟨(R (R Z3262 u119 119) u128 128),(R Z6944 u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨Z789,(R (R Z4749 u8 8) u72 72),Z789,Z789⟩,⟨Z1518,(R Z5376 u36 36),Z1518,Z1518⟩,⟨Z2542,(R Z6094 u119 119),Z2542,Z2542⟩,⟨Z3546,(R (R Z7131 u34 34) u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R Z7460 u128 128),(R u65 Z117 65)⟩,⟨Z1027,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨(R Z1812 u103 103),(R Z5545 u36 36),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2801,Z6590,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z482 10),Z4304,(R (R (R Z7761 u34 34) u98 98) u119 119),(R u10 Z482 10)⟩,⟨(R u85 Z1175 85),(R Z5002 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2175 44),(R Z5754 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3100 u128 128),(R (R Z6829 u34 34) u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z691,Z4621,Z691,Z691⟩,⟨(R u91 Z1393 91),Z5180,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,(R Z5863 u56 56),Z2382,Z2382⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩,⟨⟨Z816,(R (R Z4775 u8 8) u72 72),Z816,Z816⟩,⟨Z1540,Z5405,Z1540,Z1540⟩,⟨Z2594,Z6294,Z2594,Z2594⟩,⟨Z3613,(R (R Z7297 u34 34) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4000 u8 8) u72 72),(R (R Z7522 u34 34) u98 98),Z181⟩,⟨(R u85 Z1070 85),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5598 u36 36),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2929 57),(R Z6682 u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4412,(R Z7836 u128 128),(R u44 (R u10 Z578 10) 44)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5031,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2239 44),(R Z5780 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3155,Z6875,Z3155,Z3155⟩⟩,⟨⟨(R Z723 u74 74),Z4672,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1428 91),Z5318,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z5989 u34 34) u98 98),Z2418,Z2418⟩,⟨Z3384,(R Z7007 u119 119),Z3384,Z3384⟩⟩,⟨⟨Z896,(R (R Z4794 u8 8) u72 72),Z896,Z896⟩,⟨(R u27 Z1565 27),Z5436,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6362 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3668,Z7347,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,Z7389,(R u65 Z25 65)⟩,⟨Z932,(R (R (R Z4816 u8 8) u36 36) u72 72),Z932,Z932⟩,⟨Z1626,Z5488,Z1626,Z1626⟩,⟨Z2696,Z6512,Z2696,Z2696⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4112,(R (R (R Z7651 u34 34) u98 98) u128 128),(R (R Z295 u69 69) u72 72)⟩,⟨Z1114,(R (R Z4902 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u104 Z2048 104),(R Z5669 u36 36),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u57 Z2950 57),(R (R Z6738 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z648,Z4512,Z648,Z648⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5087,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,(R Z5813 u56 56),Z2325,Z2325⟩,⟨(R Z3207 u128 128),Z6929,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z768,(R (R Z4736 u8 8) u72 72),Z768,Z768⟩,⟨Z1506,Z5352,Z1506,Z1506⟩,⟨Z2465,Z6058,Z2465,Z2465⟩,⟨Z3472,Z7076,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R Z7432 u119 119),(R u65 Z67 65)⟩,⟨Z1001,(R (R Z4843 u8 8) u72 72),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5509,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2778 u38 38),(R (R Z6554 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4240 u56 56),(R (R Z7736 u34 34) u98 98),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1136,Z4945,Z1136,Z1136⟩,⟨(R u121 Z2109 121),Z5736,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6790,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,(R Z4580 u36 36),Z679,Z679⟩,⟨(R u91 Z1380 91),(R Z5154 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2365,(R Z5847 u56 56),Z2365,Z2365⟩,⟨Z3270,(R (R Z6949 u34 34) u98 98),Z3270,Z3270⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4753 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1528,Z5382,Z1528,Z1528⟩,⟨Z2568,Z6126,Z2568,Z2568⟩,⟨Z3563,(R (R (R Z7135 u34 34) u98 98) u119 119),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,Z7483,(R u65 Z127 65)⟩,⟨Z1031,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2805,(R Z6600 u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z518 27),Z4320,(R (R (R Z7765 u34 34) u98 98) u128 128),(R u27 Z518 27)⟩,⟨Z1182,(R Z5013 u36 36),Z1182,Z1182⟩,⟨(R Z2219 u108 108),(R Z5759 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3106 57),(R (R Z6842 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R u27 Z1399 27),Z5190,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2392,(R Z5869 u56 56),Z2392,Z2392⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4781 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1544,Z5410,Z1544,Z1544⟩,⟨(R Z2641 u119 119),(R (R Z6310 u34 34) u98 98),(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3619,Z7309,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4020 u8 8) u72 72),(R (R Z7528 u34 34) u98 98),(R Z188 u72 72)⟩,⟨(R u85 Z1081 85),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1898 101),Z5606,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2933 121),(R Z6702 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z608,Z4428,Z608,Z608⟩,⟨Z1232,Z5039,Z1232,Z1232⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5787 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3172,Z6885,Z3172,Z3172⟩⟩,⟨⟨Z729,Z4692,Z729,Z729⟩,⟨Z1447,Z5324,Z1447,Z1447⟩,⟨(R Z2430 u103 103),Z5994,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3390,(R Z7025 u119 119),Z3390,Z3390⟩⟩,⟨⟨Z906,(R (R Z4798 u8 8) u72 72),Z906,Z906⟩,⟨(R u27 Z1572 27),Z5443,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2677,Z6378,Z2677,Z2677⟩,⟨Z3727,(R (R Z7356 u34 34) u98 98),Z3727,Z3727⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36948 ok36948)
