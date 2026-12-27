import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837764098019508268) (lf 57349) (lf 57349)) (node (lf 11745419399) (lf 8117360102938608271372) (lf 11745419399) (lf 11745419399)) (node (lf 5436465223) (lf 1933420) (lf 5436465223) (lf 5436465223)) (lf 140203773452463)) (node (node (lf 1155085) (lf 9297861658262689251352) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 107761669537806) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 8560280149878373056580) (lf 8255152219) (lf 8255152219)) (lf 8389615723)) (node (node (lf 14429642899) (lf 9372062967922403770396) (lf 14429642899) (lf 14429642899)) (node (lf 137451571470490) (lf 8191237155624174780436) (lf 137451571470490) (lf 137451571470490)) (lf 6510321745) (lf 3227913)) (node (node (lf 52228882915343) (lf 9150593961442522431532) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362575929) (lf 8781713113267584204826) (lf 4362575929) (lf 4362575929)) (lf 1071984270166999238) (lf 3342663))) (node (node (node (lf 1597575) (lf 1135009370007896122) (lf 1597575) (lf 1597575)) (node (lf 101716705222821) (lf 8707854071681992327180) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 8781532981377116962864) (lf 14966972559) (lf 14966972559)) (lf 7449747505)) (node (node (lf 13892837519) (lf 900825488791437336) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 8560280120191559106574) (lf 12953460905) (lf 12953460905)) (node (lf 12839492374438441861204) (lf 8560280150977884684358) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389369917)) (node (node (lf 102815008792731) (lf 9150359772062875484200) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 8707854076080038838292) (lf 35738221912093) (lf 35738221912093)) (lf 15504007331) (lf 3391763)) (node (node (lf 6509813789) (lf 1008916280579457088) (lf 6509813789) (lf 6509813789)) (node (lf 1859779) (lf 7305793448880598712356) (lf 1859779) (lf 1859779)) (lf 128108608659625) (lf 3539287))) (node (node (node (lf 2483200005) (lf 126457260564582) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 84671925010446) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 8560289146082511536176) (lf 14698569875) (lf 14698569875)) (lf 2056419)) (node (node (lf 10134659219) (lf 7084306414808068325404) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 90169885884436) (lf 1564857) (lf 1564857)) (node (lf 1008927827197329564) (lf 130856648556636) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 140204578824383)) (node (node (lf 51129237069837) (lf 1026930677478359080) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021021) (lf 129752707727386) (lf 139100906021021) (lf 139100906021021)) (lf 128108474425541) (lf 3227941)) (node (node (lf 15235080355) (lf 1144052857240010876) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 103365904662576) (lf 127008023060679) (lf 127008023060679)) (lf 16040960235) (lf 3285391))) (node (node (node (lf 11208351879) (lf 1117019164512288870) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 1163278) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269653364884) (lf 127555966140476) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712114357)) (node (node (lf 117110136348821) (lf 9297969746852769595420) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 130851816718356) (lf 12416622761) (lf 12416622761)) (lf 122610245099679) (lf 1024121)) (node (node (lf 121508719730843) (lf 6862999537914772619308) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 8781532969282489057306) (lf 4362592303) (lf 4362592303)) (lf 9003074085041039229092) (lf 3522871)) (node (node (lf 125905424130181) (lf 84671790792716) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112518) (lf 1605700) (lf 127557309112518) (lf 127557309112518)) (lf 139104127590573) (lf 774704907143184412)))) (node (node (node (node (lf 548871) (lf 1116999921515298860) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 8117414146134136815628) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 130856648556636) (lf 7449731143) (lf 7449731143)) (lf 1076488969238724782)) (node (node (lf 9887652997285959254020) (lf 6346436649659320827928) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719401) (lf 8707745986390446866446) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 8707863109667572662340) (lf 14832853203) (lf 14832853203)) (lf 16980599003)) (node (node (lf 1253401) (lf 6862963501421172195358) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 108861583835156) (lf 35738222026797) (lf 35738222026797)) (lf 123710025212113) (lf 3178765)) (node (node (lf 105014032031887) (lf 9372062976718496792620) (lf 105014032031887) (lf 105014032031887)) (node (lf 532529) (lf 114360215797796) (lf 532529) (lf 532529)) (lf 1071983720075411622) (lf 3178833))) (node (node (node (lf 1335443) (lf 1008913531800387648) (lf 1335443) (lf 1335443)) (node (lf 828759099802173604) (lf 5682263785514463297550) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027448521) (lf 8560181059691454447664) (lf 14027448521) (lf 14027448521)) (lf 893009)) (node (node (lf 14027202703) (lf 9371810764144247308312) (lf 14027202703) (lf 14027202703)) (node (lf 64325524299797) (lf 8707908115977032499214) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839492374438441811996) (lf 8707908146763358076998) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139105067049149)) (node (node (lf 8043618172539944263818) (lf 8264925063722461151272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714830349899919622172) (lf 8781695095570539806740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 59930162520133) (lf 3277077)) (node (node (lf 4362313753) (lf 9150593972437638709312) (lf 4362313753) (lf 4362313753)) (node (lf 1459221259480481796) (lf 8117459195324550135844) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 136904835899593) (lf 3162463))) (node (node (node (lf 11074117765) (lf 139651400097918) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 84671925010446) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327672045637) (lf 8781695110963702595632) (lf 64327672045637) (lf 64327672045637)) (lf 2007157)) (node (node (lf 945840594210685075) (lf 8412471988117571960860) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564823) (lf 90169885884436) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 129757942218856) (lf 1826911) (lf 1826911)) (lf 140204511576254)) (node (node (lf 6241361941) (lf 8412724196293774934056) (lf 6241361941) (lf 6241361941)) (node (lf 106115557073053) (lf 8117360110635189665818) (lf 106115557073053) (lf 106115557073053)) (lf 125909316706469) (lf 3457321)) (node (node (lf 55528357404707) (lf 9150621013826612281444) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 120958090969136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3252619))) (node (node (node (lf 891803995751956615) (lf 1135043458626453624) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328850567662002214) (lf 129751902421006) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1761367) (lf 8560280145480326545468) (lf 1761367) (lf 1761367)) (lf 16443547861)) (node (node (lf 7822230218758660702340) (lf 7822284264148849655836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 8117360107336654782484) (lf 12953526425) (lf 12953526425)) (lf 8265145767599913156766) (lf 1024065)) (node (node (lf 121508719730829) (lf 7084387488397454164012) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575611) (lf 114359544709146) (lf 12953575611) (lf 12953575611)) (lf 9003074085041038983332) (lf 3309885)) (node (node (lf 8412526037914533249156) (lf 90169349013516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876635) (lf 130855037943876) (lf 876635) (lf 876635)) (lf 1135037413930598572) (lf 1135014318951071772)))) (node (node (node (node (lf 1106053) (lf 1026927929101942830) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 108861046964236) (lf 3825541157) (lf 3825541157)) (node (lf 14027448519) (lf 130857722298476) (lf 14027448519) (lf 14027448519)) (lf 7449976937)) (node (node (lf 1171471) (lf 6862963498122637312024) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 114358739402766) (lf 4362477613) (lf 4362477613)) (node (lf 16846151899) (lf 8781713136357328388164) (lf 16846151899) (lf 16846151899)) (lf 17114816699)) (node (node (lf 10268885140) (lf 8265006123018195828766) (lf 10268885140) (lf 10268885140)) (node (lf 33539064504349) (lf 8191291198819703324692) (lf 33539064504349) (lf 33539064504349)) (lf 123709958095056) (lf 3293453)) (node (node (lf 122608365592719) (lf 8265006131814288850990) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304816) (lf 129753378816036) (lf 106115624304816) (lf 106115624304816)) (lf 8121032807) (lf 3342673))) (node (node (node (lf 1089541) (lf 1116999922857476160) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 7305577264003856629774) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 120958090969136) (lf 5839167571) (lf 5839167571)) (lf 860209)) (node (node (lf 114361021612172) (lf 9372080980121890029592) (lf 114361021612172) (lf 114361021612172)) (node (lf 103916265447589) (lf 84672327663636) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766869) (lf 122059750096976) (lf 139103053766869) (lf 139103053766869)) (lf 139104127525053)) (node (node (lf 1946378261) (lf 900822191330246696) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187757) (lf 8191093043734633545754) (lf 106115557187757) (lf 106115557187757)) (lf 57731139018789) (lf 3277083)) (node (node (lf 1297071879068287000) (lf 9372062987713613070400) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1026937276696404162) (lf 127554355527716) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1117020816129425608) (lf 3514795))) (node (node (node (lf 13221798021) (lf 1117015862219309152) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 7231862345302922264590) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510330785941) (lf 8117450201319434911804) (lf 121510330785941) (lf 121510330785941)) (lf 8389566549)) (node (node (lf 46731190542357) (lf 6862963500321660567580) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 107762072190996) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 8707863122861712195676) (lf 123710025195735) (lf 123710025195735)) (lf 8523849825)) (node (node (lf 51129237020685) (lf 8486529186987256873000) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971869) (lf 8117414153830718210074) (lf 139100905971869) (lf 139100905971869)) (lf 134705812644037) (lf 3309873)) (node (node (lf 55528894341157) (lf 81373255860236) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 130853695766576) (lf 114912455614661) (lf 114912455614661)) (lf 68726792478821) (lf 3473785))) (node (node (node (lf 145138219417606) (lf 5829873772398985314328) (lf 145138219417606) (lf 145138219417606)) (node (lf 131403519221903) (lf 8117360104038119899150) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211661586583) (lf 8191246189211708604484) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988130267192)) (node (node (lf 2080579607) (lf 9371810766343270563868) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 8781442893991406600212) (lf 16711622809) (lf 16711622809)) (lf 9371950412022486253726) (lf 8120967233)) (node (node (lf 990895282651873420) (lf 8265006130714777223212) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819325103) (lf 127553684439066) (lf 12819325103) (lf 12819325103)) (lf 13208364209916567371814) (lf 3195205)) (node (node (lf 6912548903) (lf 107761535320076) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 127556637229126) (lf 1925327) (lf 1925327)) (lf 7449960495) (lf 878307491728326696)))) (node (node (node (node (lf 1597573) (lf 1008913530995081268) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582308) (lf 127552744914956) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14966972615) (lf 107763951239216) (lf 14966972615) (lf 14966972615)) (lf 909417)) (node (node (lf 9961593105864873598986) (lf 9297933715856727310360) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702697) (lf 122055320911886) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029675162) (lf 127556637229126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2072701)) (node (node (lf 32437673631771) (lf 6862963506918730334248) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 127553281785876) (lf 68723570860061) (lf 68723570860061)) (lf 7181475939) (lf 3244303)) (node (node (lf 999903581552459918) (lf 9298276001523035996206) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 8191147092427720228900) (lf 581699) (lf 581699)) (lf 66527500738601) (lf 3490133))) (node (node (node (lf 565253) (lf 1144021520621748288) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 8191020979543525720078) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698586323) (lf 130853695766576) (lf 14698586323) (lf 14698586323)) (lf 1666398940121808978)) (node (node (lf 1204243) (lf 8264852999531353325596) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925844) (lf 8117261028144852451348) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 123709890928797) (lf 8707908152260916215888) (lf 123709890928797) (lf 123709890928797)) (lf 1139548160517701820)) (node (node (lf 15944730714125) (lf 9298023796645367906344) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399665309) (lf 114359544709146) (lf 103916399665309) (lf 103916399665309)) (lf 107598678076773038304280612) (lf 3277089)) (node (node (lf 1297089473536032792) (lf 1117018065336205412) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1630279) (lf 8781641061171104284708) (lf 1630279) (lf 1630279)) (lf 1117020815994978472) (lf 3408231))) (node (node (node (lf 581639) (lf 1144037463741677664) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 103363622961166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134705007206549) (lf 8781541995173441486908) (lf 134705007206549) (lf 134705007206549)) (lf 7852433461)) (node (node (lf 83418980732527781374738436) (lf 9371720694350722990108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 120956211920916) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862863) (lf 8707908159957497610334) (lf 140202833862863) (lf 140202833862863)) (lf 8523817025)) (node (node (lf 103914386186389) (lf 9372062974519473537064) (lf 103914386186389) (lf 103914386186389)) (node (lf 9298023808194401697948) (lf 107762474844186) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134706081079461) (lf 3359031)) (node (node (lf 99517413499043) (lf 8117234002149041668108) (lf 99517413499043) (lf 99517413499043)) (node (lf 1044949476249747652) (lf 127555966140476) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13429788191944845590572) (lf 3383707))) (node (node (node (lf 221195) (lf 900805697581842456) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 8560136005003482988558) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122060220711062) (lf 122058944790596) (lf 122060220711062) (lf 122060220711062)) (lf 16712106168)) (node (node (lf 10268893331) (lf 9298167905236374257692) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 8781496937186935144468) (lf 105016045559963) (lf 105016045559963)) (lf 6510338141) (lf 3252619)) (node (node (lf 6375596059) (lf 1008916279237279788) (lf 6375596059) (lf 6375596059)) (node (lf 17114325167) (lf 8560289133987883630618) (lf 17114325167) (lf 17114325167)) (lf 131407277777063) (lf 3342661)) (node (node (lf 11342766215) (lf 122055186694156) (lf 11342766215) (lf 11342766215)) (node (lf 1925339) (lf 130855843250256) (lf 1925339) (lf 1925339)) (lf 61030076833839) (lf 1116999921246863400))))) (node (node (node (node (node (lf 155653) (lf 109964250415148) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8560081960708442816524) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1949806) (lf 6376005711) (lf 6376005711)) (lf 140203773255855)) (node (node (lf 1206980094170578948) (lf 6346391613663047041048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 8117450176030667472910) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 8707854102468317904964) (lf 6241869851) (lf 6241869851)) (lf 8523833403)) (node (node (lf 10671546503) (lf 9372080982320913285148) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688218) (lf 8560172037099036901396) (lf 137451705688218) (lf 137451705688218)) (lf 6510321745) (lf 3260681)) (node (node (lf 52228882882575) (lf 9371954890327439704108) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575921) (lf 96768029491236) (lf 4362575921) (lf 4362575921)) (lf 1071984270166999206) (lf 3162443))) (node (node (node (lf 1204363) (lf 1144021520219095098) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 8781641047976964751372) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714383) (lf 108863462883376) (lf 16040714383) (lf 16040714383)) (lf 893033)) (node (node (lf 7600842271574514024582) (lf 7822284261949826400280) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544936) (lf 8707854072781503954958) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839366271999406669852) (lf 8707854103567829532742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68726792364093)) (node (node (lf 120409073901723) (lf 9297933724652820332584) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 8560289130689348747284) (lf 33538661785629) (lf 33538661785629)) (lf 15772442787) (lf 3178773)) (node (node (lf 4362330137) (lf 1117002671636545600) (lf 4362330137) (lf 4362330137)) (node (lf 1613893) (lf 107763145932836) (lf 1613893) (lf 1613893)) (lf 136904835915977) (lf 3195229))) (node (node (node (lf 4630683653) (lf 136352864755832) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511141) (lf 6936669404126758780942) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043744303020015894674) (lf 8707863098672456384560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056403)) (node (node (lf 10403094675) (lf 900812294920142876) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 6493992585651732906004) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520860) (lf 127558247841886) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 140203773386943)) (node (node (lf 51131384569883) (lf 1035937876733116456) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138605) (lf 7231916395095520575514) (lf 106115557138605) (lf 106115557138605)) (lf 128108474425509) (lf 3309861)) (node (node (lf 124255955353763) (lf 9298276029010826690656) (lf 124255955353763) (lf 124255955353763)) (node (lf 127007083520135) (lf 107763951239216) (lf 127007083520135) (lf 127007083520135)) (lf 15906726115) (lf 3482023))) (node (node (node (lf 13355835527) (lf 1135033563021803622) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994319) (lf 120955809267726) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098995421161226388) (lf 129754989428796) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980549861)) (node (node (lf 6641530511650192507012) (lf 7084387479601361141788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 7231916391796985692180) (lf 12416622745) (lf 12416622745)) (lf 140202699612319) (lf 8389599329)) (node (node (lf 103914386137229) (lf 7084360466799689891884) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 108861986488346) (lf 4228341791) (lf 4228341791)) (lf 8707908163813707907236) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 8117261023746805940236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557309112516) (lf 120959433146436) (lf 127557309112516) (lf 127557309112516)) (lf 138554371817700) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 1135001673426501676) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 8560136003903971360780) (lf 2751782949) (lf 2751782949)) (node (lf 5302181903) (lf 127558247841886) (lf 5302181903) (lf 5302181903)) (lf 1144045712696787118)) (node (node (lf 11611119757) (lf 900812294651707416) (lf 11611119757) (lf 11611119757)) (node (lf 4362477615) (lf 8781532962685419290638) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 8781650085962545086532) (lf 16846135515) (lf 16846135515)) (lf 16980598971)) (node (node (lf 204823) (lf 7822194193255813709854) (lf 204823) (lf 204823)) (node (lf 35738222026781) (lf 8191246162823429537812) (lf 35738222026781) (lf 35738222026781)) (lf 123709958095056) (lf 3195149)) (node (node (lf 122606218076303) (lf 9372080991117006307372) (lf 122606218076303) (lf 122606218076303)) (node (lf 869299194305118384) (lf 1343524) (lf 869299194305118384) (lf 869299194305118384)) (lf 1908841) (lf 3211601))) (node (node (node (lf 1597587) (lf 1026927930309902400) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 81373390077966) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15101206735) (lf 8781541988576371720240) (lf 15101206735) (lf 15101206735)) (lf 892977)) (node (node (lf 14027202701) (lf 1135017067461705752) (lf 14027202701) (lf 14027202701)) (node (lf 11363716799950966136868) (lf 8781695092272004923406) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 123709890978005) (lf 8781695123058330501190) (lf 123709890978005) (lf 123709890978005)) (lf 139104664527069)) (node (node (lf 8043618171440365453450) (lf 7084360464600666636328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714816837451367415836) (lf 8781713109969049321492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 55531981545509) (lf 3326229)) (node (node (lf 6509797401) (lf 9298167925027583557696) (lf 6509797401) (lf 6509797401)) (node (lf 11953940565910645915652) (lf 8191246171619522560036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835899561) (lf 3211615))) (node (node (node (lf 13221601413) (lf 1008922877850550356) (lf 13221601413) (lf 13221601413)) (node (lf 130304812916909) (lf 8191048001141289992206) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995510293) (lf 8781713125362212110384) (lf 51132995510293) (lf 51132995510293)) (lf 8121131093)) (node (node (lf 1220629) (lf 9150341751067296202780) (lf 1220629) (lf 1220629)) (node (lf 1368215) (lf 8191093040436098662420) (lf 1368215) (lf 1368215)) (node (lf 53332690001951) (lf 130857453863016) (lf 53332690001951) (lf 53332690001951)) (lf 140203706269886)) (node (node (lf 4093878285) (lf 9150593959243499175976) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472877) (lf 8560081968405024210970) (lf 139101174472877) (lf 139101174472877)) (lf 134706081112293) (lf 3457327)) (node (node (lf 29140078370853) (lf 9372081032898448162936) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 122057602613296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1126030764565946594) (lf 3408249))) (node (node (node (lf 1188972293469028356) (lf 1144050654123114616) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 97318524477583) (lf 130851414065166) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641470535) (lf 8707854098070271393852) (lf 52232641470535) (lf 52232641470535)) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 8265006121918684200988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 8191147083631627206676) (lf 16711688377) (lf 16711688377)) (lf 9371954918371161194654) (lf 8389402689)) (node (node (lf 846763051944411276) (lf 7822257251347178405932) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8117504225823265783834) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 8117306059743079727116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175328519692063621130) (lf 1622086) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 138554371768492) (lf 1135014319085289502)))) (node (node (node (node (lf 1138821) (lf 1135014320159031342) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 114358605185036) (lf 7046766629) (lf 7046766629)) (node (lf 14966989007) (lf 7231970450385677025328) (lf 14966989007) (lf 14966989007)) (lf 909421)) (node (node (lf 9961448981879698046982) (lf 7084324427007554584600) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362477609) (lf 8117504219226196017166) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 114362497499206) (lf 14967070875) (lf 14967070875)) (lf 16846250171)) (node (node (lf 12349284502) (lf 1008916278297755678) (lf 12349284502) (lf 12349284502)) (node (lf 68723570860085) (lf 8560226080294565445652) (lf 68723570860085) (lf 68723570860085)) (lf 15101313232) (lf 3326221)) (node (node (lf 855771350710796430) (lf 9150593962542034059310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624272048) (lf 7674638258362913259556) (lf 106115624272048) (lf 106115624272048)) (lf 7047274537) (lf 3375445))) (node (node (node (lf 106501) (lf 1135012668542779456) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 7674512145478718750734) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107603027) (lf 122057602613296) (lf 6107603027) (lf 6107603027)) (lf 7047094321)) (node (node (lf 114361021612172) (lf 6198817663272125448220) (lf 114361021612172) (lf 114361021612172)) (node (lf 101716973625493) (lf 7231817312605183361044) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733455517) (lf 129756331606096) (lf 121510733455517) (lf 121510733455517)) (lf 1139548161054703836)) (node (node (lf 1946378253) (lf 900825489865179176) (lf 1946378253) (lf 1946378253)) (node (lf 106115557187741) (lf 8707601877799440515098) (lf 106115557187741) (lf 106115557187741)) (lf 64328745918533) (lf 3326235)) (node (node (lf 1297089471254331416) (lf 9372081002112122585152) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 954873085387358340) (lf 129753378816036) (lf 954873085387358340) (lf 954873085387358340)) (lf 1117020816129425576) (lf 3391845))) (node (node (node (lf 882795696851353733) (lf 1117015865977405536) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130303739076749) (lf 90169483231246) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 8560172059089269456956) (lf 117112149942421) (lf 117112149942421)) (lf 8389566517)) (node (node (lf 46732801155093) (lf 7084324429206577840156) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 108861583835156) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 8707908158857985982556) (lf 140202833862875) (lf 140202833862875)) (lf 8523849793)) (node (node (lf 51131384569877) (lf 9150611973642008690728) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 8560136011600552755226) (lf 139100905906333) (lf 139100905906333)) (lf 134705812644005) (lf 3375413)) (node (node (lf 88255274378863047984037892) (lf 6493920523659648335884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147973) (lf 107764756545596) (lf 128106595147973) (lf 128106595147973)) (lf 8389501029) (lf 3187075))) (node (node (node (lf 145138219417604) (lf 6198808653873847435288) (lf 145138219417604) (lf 145138219417604)) (node (lf 131403384938639) (lf 8560081961807954444302) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 8781541999571487998020) (lf 122609976533143) (lf 122609976533143)) (lf 136905641238713)) (node (node (lf 5838675991) (lf 1026930676673052700) (lf 5838675991) (lf 5838675991)) (node (lf 9150449853405299277976) (lf 103364025614356) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1843297) (lf 794689)) (node (node (lf 990895282651824268) (lf 9150449846254446313516) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819325087) (lf 129752707727386) (lf 12819325087) (lf 12819325087)) (lf 131407277777123) (lf 3227973)) (node (node (lf 6912598055) (lf 108861046964236) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 1704016) (lf 1695883) (lf 1695883)) (lf 8523735143) (lf 109964250382376)))) (node (node (node (node (lf 1138823) (lf 1026927929504596020) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 129751768203276) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 8117450194722365145136) (lf 16040714439) (lf 16040714439)) (lf 7449944145)) (node (node (lf 10671480967) (lf 9371720692151699734552) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 127552879132686) (lf 12953460911) (lf 12953460911)) (node (lf 1810525) (lf 129755660517446) (lf 1810525) (lf 1810525)) (lf 8389615709)) (node (node (lf 85231410240267290920763402) (lf 7084324435803647606824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738221977645) (lf 129752305074196) (lf 35738221977645) (lf 35738221977645)) (lf 15504023779) (lf 3260687)) (node (node (lf 999903581552427150) (lf 7084387492795500675124) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1614019) (lf 8707655926492527198244) (lf 1614019) (lf 1614019)) (lf 8121032745) (lf 3408215))) (node (node (node (lf 1409392645) (lf 116561655914580) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 8559955861018387841038) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 8560280138883256778800) (lf 14295916691) (lf 14295916691)) (lf 2056437)) (node (node (lf 1812111379) (lf 6346436651858344083484) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 8191048004439824875540) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103322218653) (lf 122060555403356) (lf 139103322218653) (lf 139103322218653)) (lf 1139544861982818492)) (node (node (lf 33537051025429) (lf 9371810772940340330536) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 1261594) (lf 139100906021045) (lf 139100906021045)) (lf 107598382910851810972958756) (lf 3326241)) (node (node (lf 1306097770557636643) (lf 1117019164847833190) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 12027664488512300269574) (lf 8781650068370359042084) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1925227) (lf 3457383))) (node (node (node (lf 1543626759) (lf 1117018065000661092) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877965025420) (lf 107761669537806) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134704470204565) (lf 114361826410556) (lf 134704470204565) (lf 134704470204565)) (lf 16980582645)) (node (node (lf 83418980840616371656237074) (lf 7084333436405832597532) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639529) (lf 122055723565076) (lf 8120639529) (lf 8120639529)) (node (lf 123710025097375) (lf 8781713150650979549278) (lf 123710025097375) (lf 123710025097375)) (lf 1040481)) (node (node (lf 121506572230805) (lf 9372080988917983051816) (lf 121506572230805) (lf 121506572230805)) (node (lf 9298023808194401632412) (lf 8191237158922709663770) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 130307497435301) (lf 3408183)) (node (node (lf 95119098552453) (lf 8559955859918876213260) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699792580) (lf 130854501072956) (lf 114362699792580) (lf 114362699792580)) (lf 139104127639781) (lf 109964250251288))) (node (node (node (lf 1155211) (lf 8264843990133075312664) (lf 1155211) (lf 1155211)) (node (lf 1071953480082833550) (lf 8781496933888400261134) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794139) (lf 127556503011396) (lf 1794139) (lf 1794139)) (lf 136905574121656)) (node (node (lf 10671562903) (lf 9371954881531346681884) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 7674728321559367811092) (lf 138001394393243) (lf 138001394393243)) (lf 6510338129) (lf 3383707)) (node (node (lf 2080563215) (lf 1135017068803883052) (lf 2080563215) (lf 2080563215)) (node (lf 17114325151) (lf 8707863086577828479002) (lf 17114325151) (lf 17114325151)) (lf 128108608413863) (lf 3162439)) (node (node (lf 15503532199) (lf 127552744914956) (lf 15503532199) (lf 15503532199)) (node (lf 1794187) (lf 1802332) (lf 1794187) (lf 1794187)) (lf 140203773485287) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155655) (lf 1008913530458210348) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 8707655913298387664908) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 122060555403356) (lf 5436465167) (lf 5436465167)) (lf 1144045712696983758)) (node (node (lf 1206988890263601156) (lf 7084261376612771282968) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 8191237152325639897102) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087579) (lf 8781641078763290329156) (lf 6376087579) (lf 6376087579)) (lf 17114833147)) (node (node (lf 14429708439) (lf 7084306415907579953182) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 8707745989688981749780) (lf 1548349) (lf 1548349)) (lf 794717) (lf 3293449)) (node (node (lf 52231030431759) (lf 9371972904725949218860) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362575921) (lf 107763145932836) (lf 4362575921) (lf 4362575921)) (lf 1044962122311188646) (lf 3195211))) (node (node (node (lf 1335435) (lf 109964250579008) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 8781695091172493295628) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 8117459201921619902512) (lf 1712209) (lf 1712209)) (lf 7315726417)) (node (node (lf 11879440525) (lf 8265006119719660945432) (lf 11879440525) (lf 11879440525)) (node (lf 1482805) (lf 8781641049076476379150) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 8781641079862801956934) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139105067180253)) (node (node (lf 6862900449933387776138) (lf 9371720700947792756776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 8707863083279293595668) (lf 68723570745373) (lf 68723570745373)) (lf 8634112179769926238370) (lf 3195157)) (node (node (lf 6509813785) (lf 1135017070146060352) (lf 6509813785) (lf 6509813785)) (node (lf 1459221260487139394) (lf 8191237164420267802660) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 136904835915945) (lf 3277149))) (node (node (node (lf 4630814725) (lf 136352865214584) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 7305604285601620901902) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8781650074967428808752) (lf 1744981) (lf 1744981)) (lf 1859795)) (node (node (lf 14161191059) (lf 7822176177757792567324) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 7231862348601457147924) (lf 1515671) (lf 1515671)) (node (lf 1135028616763703452) (lf 129757271130206) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 140204511707358)) (node (node (lf 1946329101) (lf 1117002670025932840) (lf 1946329101) (lf 1946329101)) (node (lf 106115557138589) (lf 7305703371390492999706) (lf 106115557138589) (lf 106115557138589)) (lf 130307497681093) (lf 3375401)) (node (node (lf 1351717) (lf 9372063005305799114848) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 114361021104176) (lf 127008023044231) (lf 127008023044231)) (lf 16846266603) (lf 3391859))) (node (node (node (lf 13355901063) (lf 1144040762276560998) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 122055320911886) (lf 61026184060943) (lf 61026184060943)) (node (lf 9003002017000365523092) (lf 130854501072956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549845)) (node (node (lf 7822122132367603810436) (lf 9297996768450533867548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622837) (lf 7305703368091958116372) (lf 16711622837) (lf 16711622837)) (lf 140202699579551) (lf 8389599297)) (node (node (lf 121506572181645) (lf 9150395803058917769260) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341883) (lf 8191246166121964421146) (lf 8523341883) (lf 8523341883)) (lf 9003056068993060733092) (lf 3440955)) (node (node (lf 8412526040113757855906) (lf 8559982881516640485388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 745551) (lf 127556503011396) (lf 745551) (lf 745551)) (lf 130307833233580) (lf 1008913529384468508)))) (node (node (node (node (lf 548899) (lf 1135014320024813612) (lf 548899) (lf 548899)) (node (lf 3288670247) (lf 107761535320076) (lf 3288670247) (lf 3288670247)) (node (lf 6375989263) (lf 129757271130206) (lf 6375989263) (lf 6375989263)) (lf 1144045712428351662)) (node (node (lf 95118293049477) (lf 8264898033328603856920) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 8117459183229922230286) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 8707908145663846449220) (lf 14832853147) (lf 14832853147)) (lf 17114816747)) (node (node (lf 204821) (lf 8264916051025648255006) (lf 204821) (lf 204821)) (node (lf 68723839311931) (lf 8560181044298291658772) (lf 68723839311931) (lf 68723839311931)) (lf 123709958095056) (lf 3244301)) (node (node (lf 122608365592731) (lf 900818893197967406) (lf 122608365592731) (lf 122608365592731)) (node (lf 869299194305118384) (lf 120957285662756) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047274597) (lf 3244369))) (node (node (node (lf 1597603) (lf 1035935129564659776) (lf 1597603) (lf 1597603)) (node (lf 1044936280432255142) (lf 6936642382528994508814) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 15101206729) (lf 114361021104176) (lf 15101206729) (lf 15101206729)) (lf 7315529777)) (node (node (lf 11812323468) (lf 9298167903037351002136) (lf 11812323468) (lf 11812323468)) (node (lf 11363716799950966136852) (lf 8781713106670514438158) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 139103322218715) (lf 8781713137456840015942) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527037)) (node (node (lf 8043618172539877081226) (lf 8264952085320225423400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714830349899516968988) (lf 7231862351899992031258) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 59930430971973) (lf 3162395)) (node (node (lf 6510092317) (lf 9371954901322555981888) (lf 6510092317) (lf 6510092317)) (node (lf 125908377215173) (lf 120957285662756) (lf 125908377215173) (lf 125908377215173)) (lf 128108474212521) (lf 3318163))) (node (node (node (lf 11074183301) (lf 1135023667417153620) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8559982882616152113166) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 7305793462074738245692) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131061)) (node (node (lf 46730922074131) (lf 9371702679952213475356) (lf 46730922074131) (lf 46730922074131)) (node (lf 104465954029718) (lf 8707601874500905631764) (lf 104465954029718) (lf 104465954029718)) (node (lf 105784551419033653416149022) (lf 130857722298476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8523849849)) (node (node (lf 6241361933) (lf 9298167911833444024360) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472861) (lf 8707655920994969059354) (lf 139101174472861) (lf 139101174472861)) (lf 130307766132933) (lf 3178801)) (node (node (lf 55528357437477) (lf 78074720927756) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 127555160834096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3424633))) (node (node (node (lf 145137145528324) (lf 1144050657881211000) (lf 145137145528324) (lf 145137145528324)) (node (lf 131403519221927) (lf 7305703364793423233038) (lf 131403519221927) (lf 131403519221927)) (node (lf 1540282755446358038) (lf 108864805060676) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16443416757)) (node (node (lf 7822230220957885309060) (lf 9150449837458353291292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 8560081965106489327636) (lf 12416524441) (lf 12416524441)) (lf 9371954918371161129118) (lf 991329)) (node (node (lf 990878240020267148) (lf 9150422824656682041388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 120956614574106) (lf 12953575583) (lf 12953575583)) (lf 61029942616135) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 8707601870102859120652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1695939) (lf 120959567364166) (lf 1695939) (lf 1695939)) (lf 1957999) (lf 878296496611885096)))) (node (node (node (node (lf 1204357) (lf 878307492533633076) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 120955675049996) (lf 3825606697) (lf 3825606697)) (node (lf 16040730831) (lf 103365904662576) (lf 16040730831) (lf 16040730831)) (lf 7449976913)) (node (node (lf 9961593097067773902854) (lf 7822194189957278826520) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 8191291195521168441358) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698569883) (lf 120959567364166) (lf 14698569883) (lf 14698569883)) (lf 16846119099)) (node (node (lf 12349284500) (lf 6420241649148895789096) (lf 12349284500) (lf 12349284500)) (node (lf 33539064438813) (lf 120956211920916) (lf 33539064438813) (lf 33539064438813)) (lf 15101296848) (lf 3162383)) (node (node (lf 999886538786652302) (lf 9298167915131978907694) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115490054320) (lf 96768029491236) (lf 106115490054320) (lf 106115490054320)) (lf 8121032805) (lf 3391829))) (node (node (node (lf 172037) (lf 1135014321366990912) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 81373390077966) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 127555160834096) (lf 5704933395) (lf 5704933395)) (lf 663601)) (node (node (lf 13960085646) (lf 6346391615862070296604) (lf 13960085646) (lf 13960085646)) (node (lf 103915996881045) (lf 7674539170375017906196) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053766813) (lf 8191345275000580702288) (lf 139103053766813) (lf 139103053766813)) (lf 1139548161054703804)) (node (node (lf 4093878299) (lf 8265006128515753967656) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472891) (lf 107762474844186) (lf 139101174472891) (lf 139101174472891)) (lf 59930162274341) (lf 3178785)) (node (node (lf 1297089473536049180) (lf 1008922878186094676) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1026930679425286276) (lf 130852890460196) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1049465172316979368) (lf 3457381))) (node (node (node (lf 1105927) (lf 1135030264486920288) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 8560027918612425900046) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007206597) (lf 8781532987974186729532) (lf 134705007206597) (lf 134705007206597)) (lf 7852564565)) (node (node (lf 46732801187861) (lf 900814493943431196) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 114359142055956) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 8781695135152958406748) (lf 140202833862871) (lf 140202833862871)) (lf 1040505)) (node (node (lf 51131384569869) (lf 9150620980841263448104) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 8781496940485470027802) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474179749) (lf 3391797)) (node (node (lf 95119098552483) (lf 6936642381429482881036) (lf 95119098552483) (lf 95119098552483)) (node (lf 128107132035271) (lf 108864268189756) (lf 128107132035271) (lf 128107132035271)) (lf 7315693613) (lf 3219847))) (node (node (node (lf 106507) (lf 6346382606463792283672) (lf 106507) (lf 106507)) (node (lf 131404458745999) (lf 8781442890692871716878) (lf 131404458745999) (lf 131404458745999)) (node (lf 122060220809366) (lf 8191291225207982391364) (lf 122060220809366) (lf 122060220809366)) (lf 16712106216)) (node (node (lf 5838659603) (lf 1117002669220626460) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 8117414150532183326740) (lf 1531963) (lf 1531963)) (lf 53332690051153) (lf 3162371)) (node (node (lf 1302559) (lf 9298023798844391161900) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 130852219371546) (lf 17114325179) (lf 17114325179)) (lf 128108608643271) (lf 3260741)) (node (node (lf 11342766243) (lf 1146892) (lf 11342766243) (lf 11342766243)) (node (lf 1794243) (lf 120960238452816) (lf 1794243) (lf 1794243)) (lf 7449927727) (lf 1026927928699289640)))) (node (node (node (node (lf 1204359) (lf 1135014320561684532) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 130851279847436) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893165199) (lf 8191237171017337569328) (lf 13893165199) (lf 13893165199)) (lf 909393)) (node (node (lf 11745222791) (lf 7822203197156533583896) (lf 11745222791) (lf 11745222791)) (node (lf 11879686313) (lf 129751902421006) (lf 11879686313) (lf 11879686313)) (node (lf 68725987057693) (lf 130855172161606) (lf 68725987057693) (lf 68725987057693)) (lf 8389501021)) (node (node (lf 85232590831888008332066826) (lf 7822194198753371848744) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977629) (lf 130851816718356) (lf 35738221977629) (lf 35738221977629)) (lf 15772459235) (lf 3293455)) (node (node (lf 2080612377) (lf 900825490670485556) (lf 2080612377) (lf 2080612377)) (node (lf 1630403) (lf 8781442902787499622436) (lf 1630403) (lf 1630403)) (lf 136904835916005) (lf 3473751))) (node (node (node (lf 2483134469) (lf 123158725681248) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 8707529813608332689422) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 8707854091473201627184) (lf 14698602707) (lf 14698602707)) (lf 2007267)) (node (node (lf 5570207763) (lf 6420223628153316507676) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319459988) (lf 8707556838504631844884) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 139103053717661) (lf 127558113624156) (lf 139103053717661) (lf 139103053717661)) (lf 2089087)) (node (node (lf 51129237069845) (lf 954873083440300072) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399599773) (lf 120956614574106) (lf 103916399599773) (lf 103916399599773)) (lf 107598678076773038304034852) (lf 3457315)) (node (node (lf 11208532131) (lf 1135043458961997944) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 8781695104366632828964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7449976939) (lf 3506535))) (node (node (node (lf 4764852231) (lf 1135032463510175844) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 108861181181966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364932) (lf 120958896275516) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114405)) (node (node (lf 83418980840616371656237060) (lf 6862999529118679597084) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639513) (lf 127553281785876) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 8781713156148537688168) (lf 140202833862815) (lf 140202833862815)) (lf 1040449)) (node (node (lf 103914386186381) (lf 7084333445201925619756) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 8560172040397571784730) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 134705543946405) (lf 3473719)) (node (node (lf 125905692598437) (lf 84671790792716) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 108864805060676) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 130307900350637) (lf 1008913529116033048))) (node (node (node (lf 1171595) (lf 8412417942723020161048) (lf 1171595) (lf 1171595)) (node (lf 1071961176731410574) (lf 7305793436785970806798) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376104027) (lf 129755526299716) (lf 6376104027) (lf 6376104027)) (lf 16712007864)) (node (node (lf 10268893319) (lf 9150611967044938924060) (lf 10268893319) (lf 10268893319)) (node (lf 104466222637210) (lf 107762072190996) (lf 104466222637210) (lf 104466222637210)) (lf 6510338129) (lf 3178761)) (node (node (lf 4228112399) (lf 1144024268058640428) (lf 4228112399) (lf 4228112399)) (node (lf 9371810785588751483038) (lf 8707908122574102265882) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407143526599) (lf 3211591)) (node (node (lf 11745419427) (lf 130851279847436) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 1818718) (lf 1925259) (lf 1925259)) (lf 131407411994799) (lf 1144021519011135528))))) (node (node (node (node (node (lf 286727) (lf 1026927928967725100) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 8781442889593360089100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 127558113624156) (lf 6375989319) (lf 6375989319)) (lf 1144045712696983726)) (node (node (lf 1206988891270258698) (lf 8264852997332330070040) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 8560172033800502018062) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 8560289157077627813956) (lf 14967087323) (lf 14967087323)) (lf 16980599019)) (node (node (lf 14429642887) (lf 6641602572536254922782) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 8781532965983954173972) (lf 35738222026805) (lf 35738222026805)) (lf 794705) (lf 3326217)) (node (node (lf 87421577519247) (lf 9298276000423524368428) (lf 87421577519247) (lf 87421577519247)) (node (lf 532541) (lf 108862657576996) (lf 532541) (lf 532541)) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 1597579) (lf 1008911878976176192) (lf 1597579) (lf 1597579)) (node (lf 128105521225897) (lf 8781713105571002810380) (lf 128105521225897) (lf 128105521225897)) (node (lf 184724396580942) (lf 8191246178216592326704) (lf 184724396580942) (lf 184724396580942)) (lf 7315726385)) (node (node (lf 14026924173) (lf 9298023787849274884120) (lf 14026924173) (lf 14026924173)) (node (lf 33538661720085) (lf 8560289127390813863950) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492372788973043740) (lf 8560289158177139441734) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139105067180221)) (node (node (lf 8043492070650799079562) (lf 900815594260381736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95509714830349899919687708) (lf 8707908119275567382548) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1876069) (lf 3227925)) (node (node (lf 6510092319) (lf 1144024269400817728) (lf 6510092319) (lf 6510092319)) (node (lf 1459212463387459588) (lf 108862657576996) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 128108608430249) (lf 3342685))) (node (node (node (lf 10000375941) (lf 138551888470140) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 7674539167076483022862) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132995625029) (lf 8707908134668730171440) (lf 51132995625029) (lf 51132995625029)) (lf 137455329886418)) (node (node (lf 14161240211) (lf 8264898035527627112476) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 7305649324896429572116) (lf 1564839) (lf 1564839)) (node (lf 1135030266232471708) (lf 130856782774366) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 140204511707326)) (node (node (lf 4093878293) (lf 1135017068535447592) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472885) (lf 96767358402586) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681061) (lf 3408169)) (node (node (lf 55528088969251) (lf 9372081019704308629600) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486466157489772093634) (lf 1441840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3473779))) (node (node (node (lf 13356032135) (lf 1135043454868357240) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 127552879132686) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653250196) (lf 8191345264005464424508) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980549813)) (node (node (lf 7822230220957885309074) (lf 900825489059872796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526441) (lf 96766955749396) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161194702) (lf 1024097)) (node (node (lf 121508719730837) (lf 9371756731943835041836) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228243487) (lf 8560181047596826542106) (lf 4228243487) (lf 4228243487)) (lf 9003074083391570215076) (lf 3178813)) (node (node (lf 8412490009117514285188) (lf 6493992581253686394892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647179) (lf 129755526299716) (lf 647179) (lf 647179)) (lf 138554371817644) (lf 1134992877333479452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964250431534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 8781532961585907662860) (lf 3288670245) (lf 3288670245)) (node (lf 7449731087) (lf 129757942218856) (lf 7449731087) (lf 7449731087)) (lf 9372022478413690945710)) (node (node (lf 774704907278172292) (lf 6641602569237720039448) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288703017) (lf 8191246159524894654478) (lf 3288703017) (lf 3288703017)) (node (lf 14967070931) (lf 8781695121958818873412) (lf 14967070931) (lf 14967070931)) (lf 17114816731)) (node (node (lf 466969) (lf 9371720695450234617886) (lf 466969) (lf 466969)) (node (lf 33539064504365) (lf 114359142055956) (lf 33539064504365) (lf 33539064504365)) (lf 15101313244) (lf 3260685)) (node (node (lf 122606218043535) (lf 900825490267832366) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 127554355527716) (lf 106115624304824) (lf 106115624304824)) (lf 57731273498665) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044936280432255140) (lf 7231790287708884205582) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 123159329751240) (lf 8560226095687728234544) (lf 123159329751240) (lf 123159329751240)) (lf 860241)) (node (node (lf 13959807116) (lf 9371954879332323426328) (lf 13959807116) (lf 13959807116)) (node (lf 11363716797751741415444) (lf 6051225691885624573972) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709890977949) (lf 120960238452816) (lf 123709890977949) (lf 123709890977949)) (lf 139104664395965)) (node (node (lf 1286173) (lf 7084387486198430908456) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 90170288537626) (lf 106115557187765) (lf 106115557187765)) (lf 59930430971941) (lf 3195163)) (node (node (lf 6510092313) (lf 9298276011418640646208) (lf 6510092313) (lf 6510092313)) (node (lf 117111478853765) (lf 122056797306916) (lf 117111478853765) (lf 117111478853765)) (lf 136904835670185) (lf 3342687))) (node (node (node (lf 13221666949) (lf 1026943873429831776) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 90169483231246) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785989) (lf 107764756545596) (lf 121510330785989) (lf 121510330785989)) (lf 8389566565)) (node (node (lf 29139004497941) (lf 6641602571436743295004) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 96766955749396) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 8560289170271767347292) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1040509)) (node (node (lf 6241624093) (lf 9371954888128416448552) (lf 6241624093) (lf 6241624093)) (node (lf 139100905971885) (lf 103364428267546) (lf 139100905971885) (lf 139100905971885)) (lf 130307766132901) (lf 3211569)) (node (node (lf 55528894308389) (lf 8781289767206029213708) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489704943750) (lf 129754184122416) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501035) (lf 3449251))) (node (node (node (lf 145138219270148) (lf 1144052856904466556) (lf 145138219270148) (lf 145138219270148)) (node (lf 131404458762415) (lf 96766553096206) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631495) (lf 8117459212916736180292) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 1677910035) (lf 9298023790048298139676) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 8707655917696434176020) (lf 16711622825) (lf 16711622825)) (lf 9371954918370892693662) (lf 991297)) (node (node (lf 990895282651873428) (lf 900825490133614636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 122056126218266) (lf 17114341567) (lf 17114341567)) (lf 61029808365639) (lf 3178821)) (node (node (lf 3154452519) (lf 96766418878476) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 122059079008326) (lf 1794255) (lf 1794255)) (lf 8523735147) (lf 878300894658461736)))) (node (node (node (node (lf 1335429) (lf 109964250480692) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 122055186694156) (lf 7046832169) (lf 7046832169)) (node (lf 14027448463) (lf 7305793455477668479024) (lf 14027448463) (lf 14027448463)) (lf 7449976881)) (node (node (lf 9961593105863866925062) (lf 8264916047727113371672) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702701) (lf 120955809267726) (lf 11879702701) (lf 11879702701)) (node (lf 16846119067) (lf 122059079008326) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 6641602578033813061672) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 122055723565076) (lf 68723570860077) (lf 68723570860077)) (lf 6913040483) (lf 3211535)) (node (node (lf 999903581552459926) (lf 9371954891426951331886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8117360116132747804708) (lf 565315) (lf 565315)) (lf 7047258153) (lf 3473749))) (node (node (node (lf 303109) (lf 1144019867797536832) (lf 303109) (lf 303109)) (node (lf 59926672416805) (lf 8117234003248553295886) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 129754184122416) (lf 14430150867) (lf 14430150867)) (lf 958563)) (node (node (lf 13960085644) (lf 7084261378811794538524) (lf 13960085644) (lf 13960085644)) (node (lf 1098981675520925860) (lf 84672327663636) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 139103322218709) (lf 8560280156475442823248) (lf 139103322218709) (lf 139103322218709)) (lf 1139548161054572732)) (node (node (lf 6241361947) (lf 9150449844055423057960) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665325) (lf 108861986488346) (lf 103916399665325) (lf 103916399665325)) (lf 64328208785445) (lf 3211553)) (node (node (lf 1297089473536049176) (lf 1035953272043389028) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1026937276495052932) (lf 8707854084876131860516) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1117020816129196200) (lf 3359079))) (node (node (node (lf 122887) (lf 1144037459983581280) (lf 122887) (lf 122887)) (node (lf 846773498580074636) (lf 8707601871202370748430) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330671253) (lf 108864268189756) (lf 121510330671253) (lf 121510330671253)) (lf 7852564533)) (node (node (lf 83417800140907063963435012) (lf 9150359765465805717532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 1212436) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 8781713149551467921500) (lf 123710025162911) (lf 123710025162911)) (lf 8523817057)) (node (node (lf 86322065875085) (lf 9298275998224501112872) (lf 86322065875085) (lf 86322065875085)) (node (lf 9298023808194401697964) (lf 7674728324857902694426) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 134706081079493) (lf 3473717)) (node (node (lf 125905424130211) (lf 81373255860236) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035269) (lf 1540156) (lf 128107132035269) (lf 128107132035269)) (lf 8389500973) (lf 3416479))) (node (node (node (lf 122891) (lf 7084252369413516525592) (lf 122891) (lf 122891)) (node (lf 855780697969049742) (lf 8117414147233648443406) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211594469526) (lf 120959433146436) (lf 118211594469526) (lf 118211594469526)) (lf 136905574121656)) (node (node (lf 5838725143) (lf 9150593952646429409308) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091610) (lf 8560136008302017871892) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 6510338141) (lf 3195139)) (node (node (lf 2080595983) (lf 9371810775139363586092) (lf 2080595983) (lf 2080595983)) (node (lf 12819226783) (lf 8560280126788628873242) (lf 12819226783) (lf 12819226783)) (lf 131407277777095) (lf 3293509)) (node (node (lf 11745435815) (lf 120955675049996) (lf 11745435815) (lf 11745435815)) (node (lf 1925315) (lf 122059750096976) (lf 1925315) (lf 1925315)) (lf 8523735087) (lf 1035935127954047016)))) (node (node (node (node (lf 1335431) (lf 1144021519816441908) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 8560280119092047478796) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040845519) (lf 8560172052492199690288) (lf 16040845519) (lf 16040845519)) (lf 909361)) (node (node (lf 11745353871) (lf 7084360455804573614104) (lf 11745353871) (lf 11745353871)) (node (lf 12953460909) (lf 130851414065166) (lf 12953460909) (lf 12953460909)) (node (lf 68725718556701) (lf 8191345269503022563398) (lf 68725718556701) (lf 68725718556701)) (lf 8389500989)) (node (node (lf 85232590957989897477251082) (lf 8264916056523206393896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311925) (lf 8560280123490093989908) (lf 68723839311925) (lf 68723839311925)) (lf 15772475619) (lf 3326223)) (node (node (lf 4362330141) (lf 7822284277342989189172) (lf 4362330141) (lf 4362330141)) (node (lf 1728707) (lf 103365099356196) (lf 1728707) (lf 1728707)) (lf 128108608659657) (lf 3490135))) (node (node (node (lf 4630618117) (lf 125357748936804) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 8781316789903305113614) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 8781641067768174051376) (lf 14430134419) (lf 14430134419)) (lf 2007251)) (node (node (lf 10109185061857406386195) (lf 6641584557038233780252) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1396149973103722518) (lf 8781343814799604269076) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1135030266232520916) (lf 129757136912476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 140204578824415)) (node (node (lf 33537051025421) (lf 1008916278968844328) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 127553684439066) (lf 139100906021037) (lf 139100906021037)) (lf 130307766132963) (lf 3195173)) (node (node (lf 15235063971) (lf 1144050658216755320) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504384708614) (lf 8781713118765142343716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8255283307) (lf 3309933))) (node (node (node (lf 10134610055) (lf 1144039662764933220) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 114358739402766) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 122058407919676) (lf 990909030104334484) (lf 990909030104334484)) (lf 16712114389)) (node (node (lf 117108525670547) (lf 7084360458003596869660) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526453) (lf 129752305074196) (lf 12953526453) (lf 12953526453)) (lf 140202699612375) (lf 8523620417)) (node (node (lf 121506572230797) (lf 8264925065921484406828) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 8707745992987516633114) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9003074085041039229124) (lf 3506487)) (node (node (lf 99517145063557) (lf 6936669403027247153164) (lf 99517145063557) (lf 99517145063557)) (node (lf 127556839325892) (lf 114362363281476) (lf 127556839325892) (lf 127556839325892)) (lf 139104127639725) (lf 1135014318682636312))) (node (node (node (lf 1269899) (lf 9150287705672744402968) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 7674728318260832927758) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869907) (lf 130855037943876) (lf 6241869907) (lf 6241869907)) (lf 2056315)) (node (node (lf 14429659287) (lf 9298275991627431346204) (lf 14429659287) (lf 14429659287)) (node (lf 137451705696443) (lf 8117450179329202356244) (lf 137451705696443) (lf 137451705696443)) (lf 794719) (lf 3211529)) (node (node (lf 6375596047) (lf 8412670155297269645356) (lf 6375596047) (lf 6375596047)) (node (lf 1581121) (lf 8781695098869074690074) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3227975)) (node (node (lf 15503515811) (lf 96766418878476) (lf 15503515811) (lf 15503515811)) (node (lf 1053962173398139018) (lf 1900648) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 140203773485231) (lf 878300894926897196))))))
set_option maxRecDepth 524288 in
private def p24912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ac2b44d4b8736352a710c4450981387e3b886fe9c3b014422a855d076d386e20d83fe9c0f122c703426b84d6081a70cc5410aa2191a70bc39b07c20ed270ac04d03cd025e02e807707321bfc38b877d00da01bc04a8097077603cc1b381ef1a0d384e01f823f0a6a1be2708c56b0b69341e6d8806d05b2341a6abcd5704311c1e3b587069c1f198c35a4e0d8d461292705c0591b6107b611282cc83cb07b400b81e49c13061c1664e078912191a3b6cdd10c091d8615f876d0ec11cbe3ea872e9c0b00a40744d6d894a06e43d1cd6d0f45380e2dc85b70a361622700c3db0b690ece1cd83b293bf2d444ef813714112d46099814d16a137fe37f870b8faa1c2a6fec39f07fd37ee1cd8051076936de0198de88f8301fc6db47a58f4a1f043ba4df9890e13026fbc68f0d91255e4ab894d0dae256a6facdc10985278e0a58135029e278a6f9c3e50d42378a6f8c4590c8e37441d083fe9bdf0bac33d4ded854a03a26f5c2c304f1377e0088dde9bd3085c68947c58f8a18e26f3c04702ae379606180ea96d704d40a78b6a9bc714142524de1803e079a6efc01f03c52ad609a81471569377601f852d0df11c966de878a80e71bfc038c7d50e490006039800100e1375e1cd8dd7097d376e22a844f1ba1376638787390371375e22a844f1ba51c9e3e487269bab07dc13c472d821a0f9c0d8872d0fa61cd239dc1b90f221dac39d4dd387fe37462e485c70c8d373e1c181b49b9b02ec06b4dcb890e35d42764dc980560ffa6e3c10901c9371636184ec9b870dcc6e0c68b05fd36fe1d086469b2313dc252438d85ce0e321f3c3e707ca3642389c76b0e251ce63e087389b7b1f543d14dbb8cca1ad26dcc07f01861aea6dbc0c30926049a6dac033010936ce33986469b6300cc0374daf81ca0d1407447318f821cc26d6c503197536ae2bb83d307951d463d687509b531e443d3842707ca128a6c3c03f1b0d0fce0118015011d0f361ce8cf1059a0f2c1e681f507e61064017843f08e9369e02784570765369603a803b028a020a6d1c1f119bd1efe3d687be89df0bb408944eb89de0fbc275486787e20fe42744833820211d23acc3750eb1076619b82b9056e0bf402681d9018600ba417c833105e1ba443347158e2a1f4c37e47878f0e0faa6d0c7710f15367e01f8d9d810a366e21388018e261dac3c847e385ca19e2380c70d00de0c963e48700862f0c943f183170fc10c9618c8325100136661788d10969305345a4419380fe01f416282c10325365e03d807d0165365624281810239364e16483929b2302ec08e4d8f9b0a02126c6c7170ee31f543b84d879b0e020a6c5c5af10d5362621b84769b0f0e9c6c2c7130ed61de26c1c77f0f921c623ecc0d305591d8e3ec87629b030ddc13b4d7f83f61612428c53f0c8d0b561b6839283330b540cc482786f218223e7c8510dde1bb441344678f9e119a683c219057e341c3a24d778cce0aea3e7cd770f9d35f634286c48f2b1f5c3ca4d7b826205244f149dd868e0b7c42bc667057120ce37086ef10651d263e18748906f27dc09b89dc8f9f20dc37888568f9b1f3c3e64d798cc61ada6bbc6d70db2209a6bac6850d691f4633887490f861f426b9c2df057135c616d864d0396066633882ab0eaa1f2a0cac195059206626b7c70b1adb1f5439b4d6b8c821aca6b4c6670d6d359e1b783928f772ddc0998a1e8f3b1e743e187ba8cef19746b182c30ced359633082e50ced358e28d85848eab1f5c3aa47598d221b2237dc6fb0eb20afa3dbc7d90f6d358632d86769abf1a143234d5d8cd60aea428c82f0de621426adcb83179e08fc4f74d5984822f02677c69119dd355e3db87d90e8909f634286c684f709ec163827c840f06f410347298f821ca2497c43708c51aee24681268d731aec31d86b8925723044958311125d355634583009aa710dc23a45698cba35122b1c1ff0a42160a1cac63b0c86118208ac5630c7a15a2088c115058a04421c8c39505820e4249bc93b126a1b5c49b4d518cd2157a6a7c36f0d911dce3e487729a9b0bac33e4d4b80960ed21e5c39d079521ae177867c88cf21ac42886df105d117e22f863f08cd352631d864308b91d2e3e1874a9a8f0bb4117c0ff022508ae11582c3045d3516177867a9a870bc433e4d4185e219ea69fc2031a7b146c2c14d3b8cba19d269cc4750c861b223a7c70b0faa1d3a69bc3970a5a00e41d446f9810a1c3437c8773075134d616f838e9a671c3c698c7c10f4934be1cb8535075134b61cb8535008a0ea2695c6630c8d34a601b821300dd349e0168025082a34962e083fe9a471ddc3a1c7ad0e85348624786469a3f17042f24d1d84ca343a68dc49307fd33de01e8cf70109346635185d8810b01d40424d17808a34561078d1380b201ba688c65b0cf1343e03b80969a1b14840ff81c29a170ba41c94d0988da18e43cd87d70f891dee3e9877a9a0f1f643ac4d05821a06ca681c05d012d33ce1bd868519e534063848cff8fa61c5267ec7d30e5933ee39787d50e2d33e63df87ad0e2133de0e9870d0e831f243a04cf5886211b2679c4dd0d9133c60fd82cc99df0dd41814ced8caa175467241e18846028a0ebc1d703c200ba675c2e9022533a6101858892ab16342cb895499cf07ec2c14ce58b1a145c29c4ce381fe11d2670c227043e0b3266fc5170ae1) (q (ReplayFast.packedGroup 6 0x10047a14f4f80b23b7e0198ede9e9b156c70b4f4b8eba1e327a4c80101053d1e39284a89e8b10842744f4380b2020c384870d0ef60c941de85931c153d0624183ea9e7f163c6894f3d99fe1d3279dc40d02fe026278ec39d1e393ce667f8f1e9e6f1dc41d34f358b82182a799c71f0f0d363601c840b1b9636341d447c183161f02798c3ef0142388a797c0c105991dde1d487770ef21d0c38381d31e5b001c0374f2b87c2352a794c2ff0d260ffa691cd2303a53c9e383806e9e4b00140354f239d361792790c491091e3c1a1d5c0450a6a0eaa78fc05d081602526e3c039074e371c0364d09890211fc01c83bb00da03cc6844dc7888a371a684c3a707520eec1de84490a2e342278ec41b1ba53c6e13280989e3304ac6e181269a3b103c68e4f17889639943d28e529e2b1a7428284a89e270b2c13c4f118eea1de439487071dc33b8406c4f0f8986130433286870c8d3b86002806c8d2302ec77043758d220dd43634e1f80ae010c7588e1f1cc93c361b9812a9ccb010c7324f0b886e1182784c497092a3c1e2a285570c8d3c1602c80351c4a39047584f038e3e1e9a765c0571d953c0601a80571d621bfc37e872f19fe3b2a77fc1771b953bf623d873c9df7041423c4ef98e16369274fce9f01113bde2288e9a9deb063c0c882cc9de710fc23b4e5389f2394a778c287123d3bbe0ad8eed818604aa775c3ff02561a4c17f4ee9890e12fa773c6ff0e16384a772c0c508de110a771c2c1032d3b860bc848502393b7e0a28e711d613b7602f8061059938962048e249c1306247044edb9d360ffa6abc4310a2e113429c87978f061e5a3cdc1f11aae368a3cac43108da11343ca879a9db3341c2784ed78ec21e842368cf508fe128a76ac48302ee38e408e4ed3803e07a2768c10f0ec21e82754c39d1d5106ce76381b31d9f1ce438d4ecd80ce0b32763c40d1d8d3b2e0bb83e787ce0252764c0bb01b13b1e0bf80949d8b0dcc17f4ec380ba102c0bb81331d83025468080829d7f1aac22c84c49a37170403f8d1a9d7b156c7374ebb8ab637ca75cc2131a253ade02b806c9d6b00fc2968eb39d3e020a758c10d00d93abe1de8d8301291f4e20d87d29d5b15dc2da4eab84a601240474ea98b82386a753c23501091f8e33087e29d3b3a746814ea581c619b40724ea3807e08d42988ea1810a3a7e6c283a89d3b1c5c38580849d3717142e186469d33038c072866d056d3a5e1de825f0ad6182274ace070c8e17141ff4e8380fa108c2e0854f1d053a4e29383a89d230e6c1ff4e8f841201ba746c5c11bb93a2e719871500d5399e2068e669d1303142214e878052079a742c55b1bf539ae7358e0a9c2b385415c40ed877a360c68140e781da00540734e839b5639ca740c235041e39fe6da8dff1b6139f60038cf69cf700cc1098e4f1c3e36c273cc5450aae0eb470384c51cef176c1ff4e75892a191a3dcc7b90ed214e2739c5e31bfb1aac3528e071bfa191a6e0c3711b8139c66ff80829cdf170412385e49cdb08d468b8e6b9bfe36d2734c15108961ed2726ce4d1b69399e0c080949ccb112c1d34e63887a137c23a4e618d32178a72fc70901113976028855b076d21462a588509cab39541d44e5b8a721e0c31c4e5987e2179272bc699094d38ce2078e329cab149c2f24e5388fa128a728c7130105393e29883a89c9b00fc7058e4b839a0ea2724c54f0bc9391e2ab85e90cca0eda722c77d0e16020a721c6650d6d39063bd86fc9c7f15342f24e3d817604f408e4e3b99fe025271cc7310e3602520ddc529037538de2bb83c69a37107c68d45618cd2158271ace1f075138ce02b8d1c9b5706fc6d5477f8efe1ee2718c59700dd38be23e8786823f120c08f4e2d88a6191a715c04f076d0fa61f484a49c5315242ae86469c4f112c1d54e258ada0ef2711c0c3024d384e01980829be7013c22b83b69bbb106c2bb86089b97015c04a4dc588360f226d5c5430ae614926cac0571a1d361e20e8063014506ee0dd87209a0f1a441ba82fe8faf06043cf87d5800a02523e9c57707951f2602b870919fe343a3e3c0331a0d1f1620f8dca8f8703ec08947b580ea361a396c1310e591be601f86f88f670e5c6ee41998c9a06623d8c3971c251eb60a78df28f53107c6e2479f80f236521d3c397074d0eae1cb83aa874b0e5c1d243a9872e0ea208dc0790235047e03c811e877f0e641df43bd87320ef208ec0790239026603b8098812701dc049409580ee02521ddc3990775020e03a8082810f01d4043408980ea02223b5c41b1b551cce3b587328e571dac395471f8ed61c7a1f5c7d507d5003e3ea800e8e7f1f5439f47998f621e7a3c2c7b10f3106ee3e181ba8f071f0c3da477f8fae1f1205fc7d7017d1da63eb87b28ebf1eb43b4475d8f921dfa39ec7d30e791bd63e986f48eb71f4c3d446398f8e18e21f5c78507d51cf63c183ea857f1d7c15f47218eba0afa37bc75b057d06ee39e81ba817f1c8405f400f8dee003a37ac6f5001d340e20580771a0520ce21f88328cef167433b46bb80fe1aea094c07f0251049603f8124825701fc095412d80fe04b21e7c39d079d0f1e1ce83c683c301f40f040a380fa028a093c07f024d110e1cf8442811f01ec04743c9873a0f22292c3a10a490ec61cd83b0876f0e6c1db43b587360ed270ec39b1c39369e1cd8da68ad3) (ReplayFast.packedGroup 6 0x18341f8860693c7030c09246038bfe180c1ff46578cae0ab24efc9e313bd132e265900aa103176467c8086a0ff1d8c3a9507d86e209da83dc1ef043141e616f82b78cce0ada83bc2eb1a21064e0c987c2a0eb196c33a50738cce1ad2838c371060541be1b8860aa0db009400987e310d607a271dce3b1c253e5e09b8092875700fc7cb8d85075541ae1bc8f86a0d305fc5b750678bae318a773c03300ae3b9c0375065978e08e45eb50638a4e3aca830c3d50fa50ae617282b8a0bf0b9433082b69d2f102c74b4d738cda03846b9505d826605345b6505b8266051455b413982722cea82cc1771675415e192806aa0ab05dc0bc8a98a0a708ec60050518d62179a720cd831c49133672084cc8f5f1c7c3d7504f86920e42826c14d010d412e0b4824ea093057c0474ea7807a3a9a823c6af0c8d410e243841320854116158822503c5410e28484ec8e5b04ec0bb8383021a1cb27f5c40d1fd5093e024824e8e5b1cb40d88ecf1b9541060c480c31dd5093e127808e9a0b05246825039870a40e281fc2ed045140f60e1802ea0770c340da47258e4a129202dc05b02f602527b2cf6500d937860088de08ac7007c2b183ca9d7300dc75c440988124062738ce7100d539063d7871f0129344e02c8d131c82389281cc6a10651024e0bb81b50e6e1cd43978cff0132024c1f28005023940de0a78dcea06b0ad40f1503380c61f4a818c1590f8140be2ac85470c8d3e162008f84a05b0d2c35c502b82fe25a2814c17d1b95409e21180630afa0f2a79fc0390f161e243c687710ef60c9479f83a89b9301fc24b82fb1b913eee2058fbaa04b0f5421784d51c6d408e2e08f9b1bee0ffa810c54f203f094c68f4e9780ba33fc3bd8e971a1d40762418137023938360a784f908fa383280dc14b01113f2601c83a68eff00fc1d345bf87a20ec2296c5170a5a16fc3bf8cde9f771dec67f805d1f7602542348fc89cf7015c73d501980b20ef280bc23b010938860978e20a02b153c2f5501387a20eca728c14d0f4f129472887a69f8f3f1c04450118cca1182807c14d201b3f1c043500b81ee33d2766c0651d993e060af8f80a0131f5c384500780ae3b7a1c6c2a10719401602583b6a007015c2028f6b9ed601b2702c17716e5267e0268e0503d51f463e88218886310c422648e98f1e109a44fc8e9113e0344067899e913f227c43b4e1b873a386a451c057080a372c38a8fe8913f227c06a88a2a00304cc7d74fff80c610741e44e37883638da7d0c2af0eaa1f2c7d04ffd85d20e3a7fdc0ff08ed3fe616482c102253fde1e4842b0832144a6e4cdc902553b4e0088ed29feb0a7c1c84ff3809a03a47f8c02903d13fbe2058fba91d321dc46f80d311d13fb620284269fd706046e54fd982ce039a52ac4b713371994359452f8a5e294452a852d14ad14be29785310a6a2aa2297ca890a5e2a1a4b1c169011d233e714832380a20eda190c32106460c544cd431d863a0c2c467830711a50c2e18e830b0622258a4a2cfd9128a16444a14e35848e3e724b4c0571eca01ba468cc0f04822f6218ec8d112c20c744b440fd807238d47f440f981fa03e40174fe9807201b27f3c03f01093f962028d0e8faf33f467f840d0fad1cc6398878e9fc714fc7034eb3807e3aca7f0c101005d3f7e2be83ce9fbb015c0494fdb80860e9a7ecc59b0b2626ea6c7c03f1b1e0e9a7ebc0371fab015c0374fd380ca0f2a67dc04d01c51be61cb86f88f3f33ec3cf4fd18b3e358a797c04d1e5e03927e7c5731c0d3f367e685970b3626e27e6c9450b2a25027e5c709010938ee02b8e3b0e113f260ba84e88fab1f5408e4fc79a66128a7e2cf510f161dc47324fc388fa100c1f54fc180ba0ef2780c1311e013efe01f8f6c9f7b34c42544fbb80ba0eea71ec4831c793ee63d284a69f6f1e942514fb58066015c6ca80951b6201b41b380f1050607bc3e3403b807605440414fb380b20eea7d8c1411f5f00fc0414ecb821a04c405d80d90e4633fc67e8eca9f5b1b2c36282c11f5718ec33c4fa9892604a20fec02f03fa0b327d3c6870d120ffa7d2c011003e07aa7d1c6850d653e8632686708d071a0c17b4f9f868a0e3a7cec5c10bcd3e1e34286c89b2311f46c84f3380ee06042428f33012934be386870b0ee634bc7c383a89f37121c20f83fe9e9b01447a64f99807a3e5e11f80849f2b108c3044f93848a023a7a4c14d1e923d427c8c4431e453e3e2dd8f8d8d32179a7c5c3f110ce139c1bd86c69f13042c3ca4f8780b21bfc3be806d00de0ef43cdc2d90f353c362e085e29b8f0c946e34d0980b211f468447498e921d5a3b4cf0d1c4514e610c87690a713e1602c8edf00720e5c37f877d0f1601b41dd8427021613f40d580830f6a1c343ca87730caa0ea27c1c3f90bc93e0624684c08ed31da43a34f7f87f213027bec04702ca023a758c0351d613dee22d8e2c9ef3012c1268f698a9a3da27bbc4931eeb055c7114f738096155411183b7048a0794070808e9ee33dbc4008f509edf00cc7b6c14d01053dae37b84269ed3023c1db84bd0bd53d9e246812a9ecb38ec37e4f638a9a37ca7b0c54d1a3d3d7e2e285c308aa3d7622786469eb7140c7acc1771eaf10147aa84268f231c7c3c84f558f1233fc6e54f5382ee02527a8c503084d1bde3838790801f003c05fc0bf0ded3cfe79f83bc9e87))) (q (ReplayFast.packedGroup 6 0x3b7c56e87c321be082477347c380ae3b7c56e812f026605340148b3f180e088488687c31b71150e8c490e50152088c1208231007e150c0418eb30e1a149c192872704d62b5c86fceb30a4e09048b38bd68a8708c40a28ad7029a04cc09782230a86298e5eb8029807e459c15a90350a4e00a41d48cfb0ef204243838eb68a87088c52c8a4114c645ac777854321bd43963d88b8aa1c7090c872426b821a438a10dc063043615fc135518f810a1c2c3c5870919fe10148b4918d9b96462e0d28feca2ab013415a9167206a00a40df8d5101d5438e000915521c5150e22884590a860bec32351898c522fca8c3cd6f010546160b086ba9df3090c3f181e4840f01841034af99df22be28c1c6151805460634f8387065945fe04080ae8fa312641ff42db85b61f4269cc5771c6e3f4c30288271a7135de6bb8354a2fb103439e517b84860a8a8bcc6430d6545de11f8b8aa2eb1f1c04151739d9a11cc1e751718a0245127b2c0571ec9128623e84a0a2df00a400b80ea9d5b0f547564d2f807e34ba8b6c4871f7545ae8b38a589a5f102c69751699b6a37fc75b5167848640aa750c5271d411f1e20780570e121c3467f8325012a343c3e3806ca2cb39d409645538aa6199c0f24f37888a3cda3e3c0f106ce099c3e351638e161dc471051618aa6150c323515f80c60f22889c13302f2444a6f1c69d1bc5457601f84bf098611140978d84a2b712340b084c2a21b0ad4886511182b64442774c5091dd145660a68d90a2af08d411d8bb2a1eb124c87a515584120a940f240cd819a01b28a9c2171a2545461c481b8a29f0e840df802e836f13fc1c481b6a29b198c2b3514b85620bca8a4c2df0599450e32385532285451e30085b2a28b39943d2813d8906112c09e84a285670acc0735143859a07b46d985b28f0b10c43c2858ea28344dc5f94dcd826a04341538dcca27f13cc7c04f2d828e0362587c10d161d348e01c8d2d0a6a08dc10787791a461c1c79647998f32402a788c039021a399422581491e211b2e1b786caa27b01b4037810904123fca89dc4691f6544e612f8606a26f44c45e34fbd9cca112c0a48fbd0ee944d63498300a26715fc1e7422f906603ac07282e3045d44c63168c00a25f06fc292512d8e562b5a895c1650989439e30083ce819b033437a4eed82ae3bb23dcc5170f7215c23dec07921cd1e163c287bca2531e348544f1385923c4a893c169173d24a61638196851b05640954285851a0a14494512582f2373a891c1670981448631286151891447e310863319b90dc61b88278a23b0ad47ec4dcf826a373a88dc2751b0d4466419802ea22b120c88a511783721e8c254509d8e860c9484e5115826e128a889c38909fe06d20f6c21d03d9444624684c48af3051c0dc42078af2081a887c0c302ae0392886c0c302b233ea885c15f091a04a286ac49321a9442678783fea20f055c4f151058d5e381a7cac5c11f29410624690409ddf123477751038a0a44061c381b4a1ff018c1ef50fd828a04cc0a68ab89d0f005474350fb84420acc0f240c78256031c74d50f982e643540b850f78906050425250f583160784633c01d02592d461fc85e68f8304bc0a5814516a2319c3e08af49f6f112c7db8e64a1e710dc22e4d85811236141d350f1849643be35885eaa1db092c82850eb8bc60fe425f50e9a18a42a2873c403090a1cf2872c2b5133e079408482090001438e0868eb1000a035a870c50309fa301286ec0c302b2437286fc0c321bb013415a80ea9ceb125c73a504180fa36e40ad9040a1b734442d950d987c60f2a86bc2b103c94356061812ca1a718ec3208564a1a3144c2614357820a0b32090c35702420d7a7cac5771f29433e1d48da19b4242aa815c2b503c9348e0228d22a04b10448124f33881a3cca76ac1371da90c86206902a86170c8418550cd88023d427a1c0331e8541b669d906ca03700cc80d4ecb806a3b2a6acc23b1ab13e7e16f8f9e9f2b09c47ca50c1806e393a7efc2471c9139a61cb8e689c4f010c7134fc18a4643026d1c40b1f811a0e20d8fde86cb0d94341458f8b1e368a865c42103220de40514d73868a35ca83cc34720f1432602583b29b57171c6d550c787e2179a70ace1503c9386e2468e1aa18b36841d450c381f6066a860c6930b9542fe2fb84ce904f209c3025035809a40d2710c77f1c423eba85ec3970f6942ee025808ea173043406b4db982b636e27f4c0591fd142de2009018a16b12340b084c49e2f052478b4df58a1237d2859c63d0cba42c62c485b48f9b0bc433c473184ae347a348d0a90e621a423b2c7cd0ec9106620c83fea15f37fc00050ad895a0ffa855c40309ea109a854c4032111429e02b8ec69b7f0e7c6df50a5882a10ba851c2171e4e34da348c1310d213b8612985e88e57140c01c844b021a05246d487070e563b82764c1311d91428632f8674a13f3a5c37e509d80d6426e00381d29ba70e6c22784ab1ba542661eb85551bf5425e0198db71bfe405a84ac39908fa101c39e50938a4e0ec270bc04f1c2d42461eb842ea11f0f5c2a683b4a11b128c20188e99a6223a27aac4051eaa3d42845c76f0ef233fc3838d0f051201ba691cd230751422627e8426899b05fc20684f908fa1332843c4051ea142162068094a107011c0474f279e4e1de2306c235011106ce0bf81b28c0f) (q (ReplayFast.packedGroup 6 0x4040644f9380923e4a842c0572109473e32f86788d2f0dbc1b48696a39b018c20e83ca823b1cbc08e51cb880a36528e4d0c5084d471e12382230a9e079245fc0d3117d47162e08f9aa387118480251c18a9a0f4c1da51bf8a9a178a79ecf3d052946f621280b6a377059c358848709893f162008fc4a37346e40d2819d11d546e645281a110ed46de04091b0a36b36f420280770a0604dc24183eb0b9e12928d9c6e903693ce679c8708a363109405751af8e161dc43838e4c82f312140bc84fd080604cc70987090e1e1d6c39c84cf0dba06d28d6c2710846170430451ab91de0c4c47151a984aa023a8d3c0e505c603aa8d2c24b0446153c80a835103c9457e79186ab0bd540f6031841d073a01f48af83cb106615ec81e51a384861ac480a51a18a963a528cfc223048e153c80a81e50b721aac15c511980c610741ce807d22be158c88c4ce399c60f3a8cec7091f7d0a3606182fb0519388e0a78e22a33718745f951999aa613128cbc51f0b054656229845b1e45464e74d8e3e9fc7152c7f151918a9e170c700c1e7037a1624700518f818605c270bc55b1c2d46066d38df30aaa0f8274cc61d1d31459e1119166a2ff00e4042870b1f0945b637b8eb0a2d32774151515b8316028a7a2c49303163d1210fc6b1043d44f61dc8f4c81eb03d43ca4e2580b2389287dc505112d43be17a812ca1cb15341d84c6798ce028a871c4930316049a831c18b21a9411e01b869e9d5b030c1464e9981522fca6f1c483026e378a34fc2131a25154e34f85529c471a8c2544e218cce0af23ffc7ff039e201a153c6430d69035e0208147054e035a708cbd3047a2e12505c13514152e3e07d8e98857f0afc5c7421f807e1dc410f4801900243323e0c14d0f81349e0e78599033131ae0e78bb097b31ac48ad4bbd89ae11d2354c6a9208d267631e85ca931b114406280e48f33326c7618b728f27015c7584553870e0ca221ac0bf0a121c243b78e208863052c0a68c6a86c30ccc09642bf847a2f6210fc3a90a4e17aa0fec401084d03ce0fe8201059900a6014900714c100a60148ad681df17ac5a8821f098500a60148bfe817f104c284916c8053154c5308029007e45a46da87090e1a363c1928773075210c405f803f22d2363c6da870919fe1dec386832517d600fc7ea82d900ae102c7f790191e3e340c07981f106ce0afc7638798817f00a48b58a61007e36d438687730752149c8b483251faa0b641048d8f088a1c24084805701960e5c040807507aa3ab42dc85b5177a15ec3c9824704960a5c82f8171022e2e2c10581cf038e26744c686f506c210d407780be8f2717ac83b8d1104ff0a8c160827e8863032c67f877b0caa126c2188e1117d510c601f8fd505b2102c7f780f30862349c3c94e1199fe015c20883d5085e14247638bfc8aa7154c5f94d2780ae365404a81ef06ce1bea2a9ca610052154a4cec527053e0a7449985b9039e417c4ce4c078d4236425dec7e301cd1f1e1fc84c48f67149c7084553807e463a014cbff22d608c4014804d0446153c80a8f8303ce43ec2a981bd037e45fc69387b2805308c4014823d22d62984140814b1d66149c87247b58d4212a2014c02917ad1ece3d98d1107aa0d5e2c485b2844f10347b2421f825e418a014c231007e0e5c140821f044e0d5c01487b51d66020c22285270e1a347c19290e3007e3b9c0e687c7177900a6118803f074604bc099814d180e013471187790e0e00a2711c3a92302149c8788b76980f08c460386b121e243b45a885c31d7e15921abc21f14cd089e89e821fa322082410f822722d62984118803f21de3f5477386ff025e04cc0a6877107520e9c29384451f0617ac3568b3d01860a3471182f906ae3e428c8d16b14c2459c118828123223acc7738527039a439668f90e51769464611890ef231305345fd50ef82ce43ba6fcc5091bf143be87786b123113e467c18f90a03b05dc80e5189a1da14fc2a58b51218e0ff41fb84c508a23a528c0c0c307520e9c29384451f0617ac0959175867603aa8b5c26b1801459e2a79166a2ab06840d58f64805300fc01482091fa944f61358c0ea2731ac42f450e5807e45d286fc94f0dba24d275ac17f1e3d337e2b591388997368c7f78f1f1a0607cc66f879d0995370e3f186790cba07a252cc36f0c1509b61368a5894c7056471142f7a0fe0bda52cc26f059920064008fbe8beb340c2fa8da28f6719e42dc426ba31209ac0548d370ef21c1c389858b0b9a0e8c75a87b3025e08c412090e51b4a04cc52c80571b6208245318ad694b32964515915504120004084910d149134be1d0851f07fd234668886790cbe13122a1cdb91dde370c888426ba31202a42a1826b1536015c76f8b1884d709ac8728543007e021438683251b1e111437c852721c61c443af8c611536052c02b913d054a46022a1d1890152150c53087c380ae1ec676f8ad68a8743941359189007e02143d882810a8600fc042870d064a363c22286f90a4e438c11187c30b6a1ec4140857714c200fc6018bd7029645d23e1c3d5007e02143d882810a87298401f8beb0f8e34ba135c5cd007e0e8c1cb823121ca150c46887c321be020c75987b50e1a149c22283250e4e438c1358adca1bf04bc099814d028a2cfc6038add221a36e40c384ef22a91f0e2e690e50a8623441188a6700ae) (ReplayFast.packedGroup 6 0x374a936c059213e01ba935c3d7076949a61f18ffea4cf1a9c323517d80ee45f2932c3790d0a3e1c13e86b7238a1ad2931c2eb239d3f861b78df68f9b197c3e642b98cc20ae215dc66105ca0aea083c1071fc11d5e3c18756a4c3197c497525fa0d235f42f351ed9d56156c72e8f5f097a3b828efc25502d21ac48ef515781ca03a415a81708f0f16f42078786a2a7088c0f251339a02421286cd1eb139626ca833c063083a43623e4c7c91b6924de1c489369db700cc8a94ead8d9a1b444c9476b8ed600441e98e370b920ecc1da84371c3135ee2ab8eda91ff015c07e47658eca19c2405c8ff101623da47fc6ed0dce23fa6adc4931d5927964f289f4959f08ec5674cf18f8e4142658c6cf12012e361b5829b07252d4e1d98564948727dc5e482351719282e04780ac91e743f447949eb8d1e3482391ccff0e4508de8f68a21046e27aa501c3fb07ea00ba4f3c5b919e216c24f2d1571ab51eee3dd813716e12556501821313cd23ce6bd89d685b70a0c16d45998b3223ca4a9c95512a527265e9814f17c526ee1b6819689ef13dc65849b980ce106c89949038dc22082405c6e1101506f60de81e68fcf0fd426047e1826e290a18ac7e107fa0c542f390670fcd0b6e0f782da91f323e450589e491f304cc0a58b52904323fc36a8902901723fc37688f8862f0c5c5a9813718d10c5e0a7813516ed0c5618b880b10420c543f349b786de45224aac58d0b2a26ea4a8c5270b2a25422ccc8c30b3223d24a9c9b90b2226da4a8c7f90b2e216a4a1c95112aa254c4e4449d893e12744254941928625042c989b6928325044a1c58d0b2e250a92ec36905fd0c461e0847683f307e4188525b87f213c42ff91f0a17f17241ff47ab82fe11f420285030e2e1eac85f8098a4b3137c302525780ae1332113c17f044d49566808ec6886b121c21a5253904e3e1a921c48d248503b602e840b01d9494633a8d3b0cb6178a927cf6f029a37628dac5c102be123412683f31e32179a32bc40502ee3b5404a800b236a1c5a188c1f5005d033e18880cf0cad41a634686c49a4b01f42118d249e8f140c7a38f50a0ab41548348a48a42b0bac4684b97a49e48545cb524f8426083c61d524d88b64012925c6450c821262924c50509fe32ea3e8c02d0386191432085230fa1491e322863d08b9491626e819692a7164c4a95243873a490a4a8c59b0b2216544a8524388220ffa6bfc5a51afd0f16419802f078a041c23c508382c6420a851c2c7058208a2794c03921453b6e1cd8f211db506362498f751dda06347858f28a483094c8cac55b232a3972392c5030e4a421a89dc4e90ef644ea91fc4f3247b3c7c3c881fc9c8b00cc7228da2a477170420f8e90a473182c30282030b09371e3b88dc6a383013c8e0523782661f5c38490009cf30fbc73c523580ba488282fc2550116417c07352339ebe40127b5c0591ed548c61fc8e96a45f1424209842ea45b09d40f0508384aa420a804d1d502824022915cfd50dfe1dc4860522985c20ada913c2e10599271e36e89c6a44b105c2174f2d821a3cb2911c2c30596044a910d0a90f223b1a68ac0371a29485e1079215842e2ec257ac14d028a2bd25e0c2351781081e10e8206a23f18b488f51218c5a448270dc07f1c35151e2a39216a1e7029c90a476981861da2157c659055d3b962478ee49de7197c8794df5848e4052080c1011de5025e20580968a67121c6fa452d8a6614b2775c07f1dd539e61cd8e78879b3b341e64f8590023e12787c3f91e1d38c671883a8a0af1a341ff4ea7841e00cc7538cf70e1a001c82b521f9ade3eba90ec4531c31132e67f877b099503b6305860504be15ac076521b9a023dba90cc037041e01ba8d0c53f23411e961d487a50949485e0df857d23b145fe8e9917ea42b02948a04fd7841e3f5a909c503006a04347b5521184d64502725c039064a1dcc7258fd4a41f1dac00891c09ed710047b5520d84a61792905c82704ed48262bb8ea9240f18144138df6a40b427c68b52038096423a900c6450c7a11828ffcd3b214238aa8fec3d7214947ee22b91f9809e404a8fbc3d5214947d61eb8da69e37103c78d51f3878e3f4c6a94d839b063fba8f8c3790d8d47be3318d6b0acd47b611a823b176d272e37789caa3d71b5436e86cf135d272e37489caa3d33064618844b15cd479e36a86dd12e54796246815b098117f62fe8203232d0a3624b828c86370c6c85a51e382be093485d51e1a00a42ec2f084c4819b00d406651df96a2130a8eed0f91f511066249807f073a10628edc25512c5475e1619196a24714248914d3d8022019c69e83b4a2eb062c27650e780f643246edcddb23ad33e667c904c9cb7142424386b102ce130a340c4df21cd1746271860a8a3314642e886811cb53c2e0ae824e8a4307fc290858487d305dc78f431d810e1c4438787bf1a620fa42ec431b82ce030c8ba8eee861f197c785430b85d6197433c42af85a6034c1574309863a0c2c18788dd0612237a187c31b061e238a4e2d1db23ba26a436e89c4978308f45e051dd8db61bcc4d851db8dde1bb436a89ac9b5b013415a81ea89ef13dc27d8cae996336b465851d98b8614928ebc39b1f35276e4ed8a1f028a2c7a4edc149029a276a26cc4d909a60ffa8eac141010504fe09f82390111474e2008f70a3a314148a8443f887e)))) (q (q (ReplayFast.packedGroup 6 0x35342c58fab093a19dc304449da5961f8c00c802d03ce1272155c803101e1fcc1558816893b1274401916b0fe6174c0e689ec893b20443fa880710360aae16882aa854b4aec32982eb06fe20ec6b3836f07ee0fd41cf83ed073a0a946a68ffb0cf2168c31d8d4f0d8e13a430480fb04d90a9632982eb239e0dfc41d836f071e00b400c802b054a12746b28345068616bc2d480e503ce0aea24ec6e710310a96152865305d60dfc41d8d6706de0e3c94983f5003200ac25f80e90dce212c3ee80d30fe2127434e87e524ee20143db92d7159a074442747f19642174c311884f0b522c7a329c2190ca61b9c4144653a572086443188150ca6209496e8d8b0b52162c2d187f1105620b416881cf03e2174c28b85390c3e1ee2431c7e325712016373880490771b9c42c432f85be0da4197838e86ff0dfc36a86cf10d10dfe016801906fe1f8c3678d4d0616211c6c585a303d21af41f683f70c0a1b3c42e881d0ff6218c0e785f31769163e41e865f10750dfe10c86cf106908661bf92b90dd2086496088470b524b7210cc6e910ba4b0432f884d0caa211c96e8d8b0b16168c3fd87e310c60b5c14981f1103a145c0e782190a72163c3a2465f873600641cf802b0f9a197c8e792d905ca4b2296cc39b073e12e496c52dd87360e741ecc42d07b120e695b86db10714b6e32d92c4a5831ba4379885492a30fd4015812b12a2049a22ec66507360e7c22e468b8cce1a2c19d86b4a56f1bcc36e88588f6f00b400c92c103d5159e37992b684bb022c12e41cb87420e6c0e581cd103a217433585668b1f1edc309858ea5b3197c22e52d787420e6c32e85669f47196c7d152af805a006433192aea5ab383c2d94809900a1bb44044d35868e34d2969c3f707da29661b58a58a5a30a6c3054fab85d60dbc7d586c6a59f174c40352cd80320a7c04752cb87362f824a8c4dd0eb1216e4a8885aa593038c23144658cca11923ffc7ff0396073440d52c786f609f2609c3870712304a3fcc7fb0dc21fe2962c6851b7d4b0e32e8564a58315a40f1469787ee0fd41758697071d4afe95e88530dc2215295ec6e70dda21a295dc83d0dce211a95cd2b9106a1b8441852b98dde1ba443452b78dde214a79fc0591e7d4ad60bf8ec09c7b0b9c5c6413d827a3b240d28e3ca56721442f145f599fe1dec2fa45918b22164c3fc52b183f61622957c66703d1371e38b8dc70e31216e3fa859b10b54a4e1fb824b25251c5610b8714a45738cc11d8d011b6946ae331855ea17f108403e8491217d364e109922a91cb0b146c9431fa3560c1c18f88e4a55b01fc2468ea8854f18fc15352ab884211bc92d8d86a553170420a860aa54f153c50c4c07829e301a952c039219d276602b8ec08f5f1ebc0a5814f028e2762951cbb71ac61812722c56d1c89389e7dc8e26a2eb123c8174983892240ba4c0d17513061b544c05255895a12ec78c51758db61bb44c446c3842e0c822c3cf210769147e2c285870a3e1b0c20f860a94030d4c5004da5a4aa369257ac3d31c6d2826342865b0d69280625e8e4293a7274c0a48a008f5f2bd43d78a0899cb124c21091748e9310e422e46718c9619c2156c66905590aae32981cb05561d2483d475785561d5c6724bbd820a2ef2950c3491fe94a7e4df86ef134d3e860868fa0a0f70a0c83d4fc3890e130a011c0230026038a76ecedd014537c61758d66976f1814101860a93ab156c2f247af8292053c4ea47ab807a08f404245f18a4216141d0802e8bdf11f420280770a061eac7e185f10bde0264267c7af099d1ed62e086048c6f14143da453d88a237c229dc53b0c6e14f2372cacd166645145db46d98db21b9294ec3fb1a494a5e1fa9296a537162c05480288c9f1ac43274cf18fa638dc008822e8c9f41443278cf0a53334ec85083b6a52f0fec2f15109889e3a9e70391089a3b10441ea842e9317405c6808d1c930f08d475349758afa44ba4b9ce07089e3744748492f858a0b040cd42ad875a24ba06ac0d505591b6636c89750d9a25ca36cc6d90da6261a372c98b12ee1b944c4431b809e115c18d43fb89120fec1f791a09e433c8491d424f82c6093a94ac2df05ce07a2949d28d0bcd4a461288daca51f199422e528d8d4e1ab46df477780721dda72ad08b1ca94a2e10780370e294a260238157250602d2943c15d049242ea6ddcfa71b754a1616382c104591e962f385e50d32149c3d24ea1807e1ac482885e304623a82143c1ef050e0862843c5c124a11e4620280950f22421a7c7cdbd07d63e3c2525283849a023a8bec47d22f94a062498126a46300e402c806f0b2642da846c4f508fa42323c7cd310f1e42aa7ddc41f0ede48c47dd5093888a424a93fc4cf04be1af4305527d87c6409a845c057080a00e4845527b8186055c0238dc6a4f310f426f8498a4ef0d241c74feb8f3e3faa93ac395200904767f58181090a02ec08e87169f771dbc3b98fbb0f1a13cc0fe527382c23d9a933c46f079d3afe209848f07fd24062a592670bcd1bc6237850e8daf1bc447688f10dae23aa378c6f112021b7c47b46f18db21bc447d464f87f23afc77b45198c9e1462725c0571c961c647f24fcb807e3f2a794c0571e5115fe033857f079549c621184b29f973a5c7e5471580ae3f5438a8d1c9baf15dc8f944b3897212cc25e8dd6a4df17048764dd388aa) (q (ReplayFast.packedGroup 6 0x3b721f6c247238e37d411183ed04e245a22e9c24d1efa0f6c401458f809209347ef8223204246422c0c2571f05159e6d3845702ca37cc73c91e0899b0ea42fa876e893b1bdc855445d80321704211807d253a39ca1fbc63f09310fd61298e851ec20f821f6c4230b82471c138860b0d0a459c6b443d983ce07940df866d0c8d0e860fd85a11ac50e7e85d8d7320090766618819f815628520cdd1b9034e068c0cf887a820701fc24b8f1c81f705947be807b091a037600c80c3008e3bb40938769033624bc07d81031d4a076407140db81ba000c06d439d80ba102c76a80031d850e6e00c815b091a030c78c87691b72011c77584c31e62136c1c7c92f171e066a102c5430d6244420ffc01903fe0814017438d803237dc82b86c886ff3f346b189448627065c76e42af82662d22152c4e31bed0a8620883d1079234f41e3429fa42e310410b82131731097690b8c1e843300cc380808683d700cc93641dd829a4ad2010c17f0bdd00669658021003208620e5c40103fa3d2c1de402d99522aa466c9235197100ae02e84cc80330a9400c80210056498c434402b804219bc2e992be803300840f5836f03ba162c00c802b005a163c1c98391054a203416f82e70ff20c144348d71103900b600c8021257d00ae00c81dd0b160084150829b053e0974152802b10d100660f58021005a0a946f882a1053e09743fd880d03960b6c00c903525ae175c5c84019804207ac0ee858b054a37c416d8111053e203412e82a10ff6072c14d8813109a0fd43ef801905b241ec3a38755055e207433083451b7e131496687db0fd10b6e1b782eb071d077616d839b073a0f640ee42db83d60dbc01092bf1be237bc189881084bb0fdc14f85e683d700841bf402b8ff62134409880d0396192c16d4019803200ac6d74027821a2c6a010c7eb07da07742168581258a07ac3f583ed03ba008421685670b020dbc01386af071a0e44957880f01564a6c24e89e883d71fac1f681dd085a160434285f30ace009c016801900561ae481686b308ba0d34404808f0cc603ac0f589e50542127440b40218fd60fb40ee842d0b021a142f98567004e00b400c839f04ba1ae4816834d101207ac04789e5054200843ec439f87420e6c8d5425d8fd60fb40ee842d004e0e841cf86a90b021a142b3836f0d6a0e3433292af00421f9c12e87d9893a2ec21f6d0770cb64b143f583ed0fb1174e1f687ea804f1fac01383ed885a0772013c7f30d0a20543f983f70742009c1f68567103637f494685d290330a8411647f39032160224ec1c50fe641e424e4819a0ee1f6240bcac9175a39a44f448158cb636fa407c34b1fe91fce1d0839b22991fae0ee839b073a0f6a3edc3f707da23cc6e487ae8cbf2dac62d45f782ba46a22c8c03f1d3916062c8858110d917ce1d0839f1029174e1fb8ff50bca1ae22c7c2a506de0a7c8278d0b11ca1fa44a887df033a49143f541dd9032077441e858f0db621222c7d2c50cb61bb442241dd83ba21142c786d51091163e2c781dd108a1bbc41282ab85420b9c6b341dd83ba212415292db108d07762c782ef03ba344442341dd87da0fdc2c782ab0d7a181442085f30d32077441f85e30ba633322c7c8190fe6211427983f700320fb40158d990fb6197c2c792db10921b7441282eb0fc62e3440b80e90c16203c06985f715c11fce3f9802d003219bc2cd881f0b7220fc15288470dde1b54412884906de34d440b81e918d5207e15286d5108e212440dc663258920661528846902b199c32345678ace20a437688308fb31f6495b88288b231b6c36a885280430e841cf859110b600843318d5e8b031b54376885880430e841ce80210b01201e88f9121188d1fde5d88bb50ada2e9a2f8c03f1d3d16ae07588f28b2316443fb859b10c100861fb8019004e00841f6802b073a2edc2f8860483bb16ac0ee455f858a0b2c116421984320a9441a437f854a0dfc43741dd87ee0e841cd88070cba07742f3855e8baf175c967880c8baf175c2ea885c902318ec363480787420e6c96141cb838a072a402c0351e59200e8d1919e8fff0fe47c547d989e620e206ac65901a90b5e1cf8ebe850f0b5c14342d385a61f62067c2d3019d1d5e21287568ffb1b744e547f5890e448a338c03f07510b7616e867084e7011c887420784e6081a2bfc41b0afd1fc61b7827c854b1a6415247ef87ca342204bc033012d1fb620d8d388fcb1224868452d8b7a14b23eec091236d1ede16291728eaf173490846e5806a42e234bc0371b99031e1fc80c68ca7053c8814313854a086441a829b054a215410c8835257a0fdc016801907da0e74304867710ba0aac3fd8597053e20340f381cd1762168c42342ab87420e746bf42a5854a0aac95f42d1825623ca155c2ab07360e7421683da85570a943708844854b194c175837f07420e741528697071e0b1c1b7836925a636fc3f1881f10461624324865d062621246c582d0854b0a9432982eb06fe0fdc1f6830505564b746c585a30b521f8c33c86490c760b441b786c7171a182224ec7ff0fea1fbc0e887ec85a31ff4432885f103e174c16881cf0ead0aae1bf8849060a0a94279865305d64b2c1b78d6725260a8424e92cd02ba05a40b1808b1f3e2e343db92d70556188c3728531107d127632982eb1ace0a84949830507ee0fb41ce8b8d053e) (ReplayFast.packedGroup 6 0x4884022923d03fa072c0bd878b0f121dc467f877b074e0ea46818fef0a5615c60f98cf50f3a15c225ec4bd180121be2128a9d199a21a674c9140897b12f44974865963a3a6451a484d87120e1c60a44bd884a21a425e824d04aa0e4442683e112c6352c6d385dd0222299c4a8851310c92136126825507221094426851317c23d8c088886597ae21943108ae70a0e0e1c08688a490cb18d461c484d849a1094437824d10c912f64348425097a144c4ae884d24be258c025929923b626861c889c492c718d460f495d92c621940258f68897b10944ae83e1109a01ec212886500963cac85d83b3097a113c8638d7a92bb25744b1cf7915023a6463f495d884a2194437c0b510de254603d8945890e10841ff492f8c3a2ed2437c54d246521b6283883a90d3126c30e85070f0b00dc02c84011ed6072c0fe810d0f161e243c687db0ee21dec19290e91f923ecc03785370f09219631a861d184120ee02c8401007207f40e58f6b0f161e2408687710ef63f241d483bb0caa355a171c2e3107627d242dcf5b0f2205d442d486380ba140c6488fc5247a48847ad8b2b02ea336c7bb8b8090bf2f34426c0a514cd20ee41d885f1099218675a8f031c19217e5c5885da19a1e2467f8d030ef642dc0f984011f661e34192878b1b7a3d540bd817d00ba488428180371faa3adc108819d1dad216e5828b5f1eee3222426c83b1716213442cc0a514c121562228e229097055c422c0c30ed22022420c0a5153920ee3148cbe8f430434113479ba00a493471646af9d3230422a2c05900723dac85b806f0f360ea2251cd8d034a23fa236ccd71d322a8a196c0391ed63f24768900a85c7128c5fd89f508da0cb4212866d07b60b8c2008545219911b62368bb10f4210047a880a515361abc665446d849a1004330846d0096153485d83b70bd61ece0978445107511b6052824d08d919862008425074643341ed85458f1a0c9402c80391d1e1eca196c24d1a3e149c5d888411f3a198c34c80a50b8201ec86682e3006e19843c590bb0a8a36f4097832d1b222a9a420d0cd008a4312171c24d1f3a1a6405285c100f6140c2128059219a1e2c3c68dbd064a3ac442080370cc228bc841928905c51e8612680a50a06100402c90cd006e3dac3c587890f1a0434087810b1b7a33fc3bd83251f6601bc105847f217604bc3b0902924423b5a3b0c61d155511fe2128a8716063d6c9448b5c88db140c200839900b243343c587890f1a33fc3bd83251f663ac442080371ed601bc087810b0416296c03b8791244240a40ce87611f1e1e8423f846c908310945288ac51eb64a2459647b38f161e243b8877b07521ecc1de432d883e204441e41cd808a3f547f481cf039a06bc0d5832c8fb700e402c84010f161e243c687710ef60c947e483a91f663fa475885371f111bde2fa86fc89471f6c4258bfb10b201ec2818401084a1bdc5d883e1108221146a590c910aa3d442ab844508721e2c3c684611b7a0c9484184a3029e345460a46f78b82100437b804b0a9a3d848df83b704aa1a642228bd7029e3d1a37bcba30dee3062425c84b17f521664f486f713fd18de0a786369097212c426c6f7178d212e5da862117291f6e425884d237a140c7e283a3084a1f6c841851508be2b241ed89b50dee47a23edd0cd0f161dc46de85c1084a215423d850317ae00e40a787da90ab208c05a48538ae64762426c6351861212e42591bd21062132425c84b1f8a43343c683251592345c573484d909a213e30e8c38909b10941d183db1096140c28a839107122682425cc311093188466048478292053c57b484588f611f491d86f71881210660f86f7190120fe144895c907b107c69083fe90771a647a347e1821a3daa37bd0cd0dee3452171c2e3094a11ec24183ff083e364452542e3829e1f8215bc2731bce0b8c15b46f580b23dac85b806f021e145c0f887b90c4214e203cc0791e8103d607a86f490731ac42f1483584961a9c7ce4019803242fa418c0191ced20b600c8ea6905700646dd4829803242b2079c01901e5041e00c8106904b0064932418d803206320fcc01903f103e600c80f89047006469243c580320f1240fc0191a35136600c84d8903b00648e2481b8032468240bc0192081205600c8e948c07006430148138032408a408c0191f4d203600c8f9a9013006477541d78032075a1ffc01907fd00be00c802e86c3124c1b092808b03094480a43fb803234941fd8580900714c411e85f0874b3ee41d2467f8cfe0bfa3cfc79f1ccd1fee7dd8d2c8e4b1a84392411f9c72047a3fccf2120091fce00c8d250fce12242458f071e551fbe34a83008fd711f427a84a48fd3006470e842300fa0ed41d9854924e2374c88447e780321704692842300f6471422e83fb0ae6178c3efd2530f691f6e1d484a50a4e3982262c4c51ef91f6612489628e8f1df48d787808e0346b42b9845c898b09247bc81651be6369c22b82970aa215042cf86071c0e35d426246b5806e1e2c3c4878d0ee20c941d483a700de071c066413b82760472357c07708020e643c587890f1a1dc467f877b064a340c85b87ef0bf21cf2330c01900b21e243c68e970bde0c941f7841f0c061a1403782090cc119b61268f608cc3353c151464b87c2439a2f9c36f1f0d17be02c8cff0ef63f9466f90b68b1b163485b45d79dea))) (q (q (ReplayFast.packedGroup 6 0x1e2c38380591d621a8c6de8a2d222a4a1c514417d814a07142f682810a06296c2a290cc80df00b42e69136805b1004037817d089200b41968cc8805b1124037817d0a060244212847f191a3f14016923d1eb62c9c0ba8f7716f911fe224806f02fa3aac02e8f5b24422cfc40f815716463f14643444980de05f420084490aaa3d443c48cff1a06097c26682450446454c1cf82a2889301bc0be902100ba10047a887911eb61e240ba8cff0ef6340c6d1825f0ad62d042248adf1f8a2f9a224cf75049e441c1f783f91a0e183a0bec17d19a601749108ccf103e2ddc0bb850724790fd624885c907fd0cb62e08eab0ab639743d98ee080df01bc5339021153909fe2e0825313a901be03780a508023d443c58dbd0a0644dc2e0882304a63aac23d812f1f1a12920f9c01922e901be0378aa320422a82037c06f084a05f41fa8cd282fb408465f407380e63b22037d0f3038a40844368c8080430b8c0378021236205f40f9805d197a195c30a8b7f0c5a31247c9815724262ca20f9c615155505f6200842502fa1554191844504fe3d443c58dbd016a3e4c0978f1482fb18540fe827f00ba195c02e817d16c243347aa92210f1a05d4645832509263ac47ba8b0682fb140c02e90cd039648f4910878b0f1205ec0be877119fe1dec6818fef03e60cb213fc615198107f630a8a6a80430b8c03791b1004209fc0fe844919ba2aa402e8f5b0c422df46238f9302ae43348b68b26889310942ad8f2a83fb140c20084250aaa07f480284451ea21e2c3c68dbd064a4454224847f00ba18845e78f731d622b7a23fc42500b23ac451e8f73016911262008f510f1a0c945568b8100b23ac43c89221165605d47bb8cda84ff008465e8425197e07f62aa804904a63aac05a8f731bea471c11191a513ba215c0de827e804307f42c780210a0607143ca92350ec100861cc844908fe194464480211511194620083991f8a43343c48cff0ef629a403b805d1eb61e449108d031b462dec0ba8b250bf23bf47ba458f83fa163c2248aa1246a333a2c7ccd1246a2a8a23fc86315591126212844883fb13240e2842500b2163c28190cd03fa1e341928eb10ca2112423f465190b62a222c7ccbd084a32fc224c58f016901be171806f13ea460c22441a5884a06948a0444988922fec21286f700b243343c683251d6230042aa8323088a3aac380812f211a2b6a224cbfb0ca2140c0e284010732109402c90cd0f161e341928eb110d21bd43ca84490a4e2f943cec03921d11126755844915ba055c59f479583fa321a37ac401219a01643c683251d621e2c6de8503038a0e641298eab0a9e04bc22486f51b221a6480a46f583fa2d6c0ab8b008ca3140c0e28795014a43343c4877b0f1a0c943c58dbd0a06071421291411d5604bc7298d910f3a194464780390dea4a923cec059219a1e341928eb10a9e2c74866878b0a0610041cc8eab0892055c5ba479583fa322a2a2c78b0f1215143c6470184a61554191924d08a63c8a2a2c77108db1dec192854480df0b8c4fa806f0b9a43ca037c06f08da10945f286f79e9a303a236c50700b2108403e840108da155419184450dee32fc7a8878b0f1a36f419291151d622dcc0c68b1a8def10042128eab025e2fec7a88f470f121a643bd8ee11f66171423485150ffd11b6212846d10d23242236c059084201f42008399084a094c2c7854f0bca16ec37b8f510f161e3403c83251d6211b45b0862116851bde6428621183511b60c68ad0889336f4755812f00f2120c2dd84a50d323b82037c06f08da140c224446d99aa3a643108c3a80df109422484f30a0611b421283a3080200e4037446d812211b48a0406f80b2012421082530a9e17947c185c31c020824112821d00de3bd489d86fc889307140fec1fd0f1a0c943c4877b0f161dc401c883b1f920ea422486f48a5704344eb43fb8b821c041fd8822834b0a042a2410b89fa132c75b81a502163c7c3ca8d82898b01f440e43fb87f63f8c41c42e393ea0b8c295862910b21fec37b87db098a1fca2b3c07b0acd131602e879d198a332475a8719064a34547588c37098a2c6a3cec05d0f3a330c75a8719064a109475883e11b4e2c623f9c05d18f231f475a8719064a34547588c1915fa09347be47db97622e8c5d9879d884a1f9c33680b48def1fec42c87db10be109437b8a9b0fe6332237bc85f0dee3de442046f78dee331461b879d1a291bde21286f690bf31f454087e718f52166314885e8ff721643fd805d24422ff23fdc85910be1fec5c5485f80f620746004859925e2164316885e90b31094316885912a1257620f848700f620342e481650a7a3dfa4a8c95d14dd24be3ed892f093617b44a8878509fa330a4aec7e7228125462f6849b0f0a13f454c87e7198924be03d881d21e62a723edcbb117661f9c529479d864a44a237bc7e7016914ae8c1852a8beb2a0474c8c188997010c02e8eb1021a1bfc37e80fd20061dc42658fda8a57073460044bd80ba17d20e6c2e3097a073429584cd049a3df437b8f7923c61d9e58c8f0116e11bde02e8afd0beb1bdc758452b899a332c7bc8c7e899b02443ce41cd85c612f402e92210122126c295879d049a24bc3ed84cd03fa149c2fa85eb21e21bf43b38699039a2f5a497c49b10d91e7621280b48a572ed4283852a899b0114266452b80ba) (ReplayFast.packedGroup 6 0x3aac171804501fa3c1461041cd877a0aa41fa802102be045404084250772012c05e85cd1d56476c0e68c150b1604441f083e9028e043443c43e995e2411c56140bd877a0aa41f484db07720ef405e83f487d30fa41de82a901020ee4171858f18962e6c01a869e87d30ef4154811515de185457843bd855213341fa8021091a44dc4118a6e8217108c08587e885530fd4010815f055215ba1cfc15f091a2f6426185df07e63c6205ec0bd100d0aa675591368217042c1f04269896e46fa113c10d006a089a039c74b04d10086039802105521122085ce1d1b5615544b983b68043042c31283b9073e00840858073077a02f430a8b7e877b0174010809100e6045403d8401156200d40868eb11eca400c37e817509e61dec7f7846920aa219c406439f8b1e042e085844900e60aa60528a40821711240398021022a10941dc853b0552042c1cf83e9157a3c145c0439f873e03f47828b60873f186c55f410b8552162c1dc807300420454212839f157a00d408680fd044e042a1cfc2a90a760ee4224805900e6008408a807b084a20741f48e6f0a4e0e7c01a8eb1021a03f437e822708d90e7e55d879d15650aa629d83b9089201cc010839f055202f425e8b7e85530084039853b01220aa45b9439f822a2af48f684a282172d7c3258b7a80e718a43178072808b2b8c56180450c3614c457890e9103a2baa039c021010210941dc82e30092042c1cf80a507d20ef4780807315510fa67bc8f4c873f042c1dc808105c601241cf8021022a47b45778c4700e715541db844500e5042e0108449014a042c54e810b0772020417180a5084a174c54d410b87d21c5c38c8771064a132c78083b901020b8c0e2849b022a2c9c58280bd0bda042a265cf01094710941dc808105c6174c08a8b1888930e7c5e343ed8072364a1cfc62d00420e7c2b7904b23da318c1c186330042412c6318059077a043475881470e061ce40dc84fd1992012c03d83b9017a15546628ddb076d0e7e319853b22620e7c01042a980f620748108a4d246a2de2010cbfb022a02041dc82a900420fb431284cb15790fb608a8449014a3d6c2658a2a877b045458d42a988920ef408a808108020ee41f680a500423d443c48cff00b2132c30d8a2909460aa4910846c89472abc42e8a2887db1124040840107320ee42a280a500423d447ad878b0f1a0fb419284a28a8b11241de8115014a3d6c2658a2e889311245e343ed890636f403c85bb07d9136e312861b1895132e01a85030fc10fb67558e5d0ab604bc2228e571dc10ef604083b900420ef41f680fd022a2ae426583e90e320c943ae923087db0ef41f640fd80b23ac408686fd01fa1dec2c644cb814a28da127c05d0f3d04561fa8165008e045426d87d91f260e6a08ac3f502ca02041dc84cb022a3e4c2a24115849e0fd426581150b1e10941dc91811785163e1dc80810a8b189417144cb8a8a0fd40b2808108020ee42c780a51f260b8c5a08a691dfe1c6419284ca8b1f15141278bce822b01642a283f51efa0594040842507720e8c8a080391f260a74171858b07ba04544a0856b216e1df43c087710e0e38c226dcbc7049f15141fa90f302ca01ec2b7824f0b1e123407d80c31b72063478c84db0985163e2a290f314c2151402e8621244218b41fa8b41182230340bb923f12b915be04083b90c660b8a2a2c3f502ca3aac29dc081077218bc17144cb9d722e42251ceb9149d1126319844888ff18ac5d9446d8b823af474b841f16b5112604083b900410ace1598f2e87eb02041dc862f00410fb604083b9004218cc5e443bd81020ee401084011e7e3d421abc41f07e906f624883fe817b012482583ed0aaa37cc05e82450446454c0f381bd057206fc1ab42a9947e0fa455f40bd87da15546f9811120960c8c22281c5084a47b405a8df3074602f430a862d1871036e210915a817b318c224815f017a051c58d40bd98c63334224848d00b2100458d810d1d6221f437f86fd0a7601c43bd8783100a036c1de80b9017a0aa42b786bb025618e40c4867e88932dcc56f807380b200d408680731d610fb6024849b084a0fb41228f7d2092174c224846d08fe18545f4447f8c2a132c570446d814a07f2224c86f08922c147808b5e8893071443643eda26e0e7e28385cd0936071441d8be0865b0a0c4c841a5a062418c249818b1db101be128902a805b0dec79a402185c60084016806f084a05f604880ae80df0b8c010802d13f601bc86682e3004200b4037832d034a1e243bd878b1b7a140c0be839f0ad642da1cfc2230aaa16cc77c832310aa2f5a0d2c78d064a1e243bd878b038a17343b885030bda06944f8432d85c6008401689cd05c60084016817d07da286a0bec2e3004200b48de410b907600e47e484a30caa042a037c2e300422854016cbfb005a05f402e865700de2cfc8668f5524421e340ba8c0b064a124c7588f7515b901be037824502fa2fec024807b0802088c19685551ee640148a98395073e0f647a882a308721e2430185ee865b01bc1408bfb005a05f402e8657038a3e4c224832d10c211fc0ab846d24262b42236c5030bda3f148668adb0f121e347dd846c88ff017432b8b3a88933c2c1278b351f8a2ac2196c66117a505f65fd802d00de05f40528a67048a42ec09780a50a0610042aa8f73200a11147a88da91e8e)) (q (ReplayFast.packedGroup 6 0x1ad437b862f1046122424583fb0b820f04118823517821bd460f43c19046122424583fb0b820f042f186b10e610f062938f070782083c60f46f78b821bdc118905117811bde20184fb1b3d1bd678391388d6b111c1fd807d103a18bc66142bf80fa207415f8ea317950afe31a8c40812b49bc35786b5012a0afc746920f04be38446da870919fe472c52d42bfa4de18bc2018037057e1aee27d8d9c812b1abc35d881d00360094136926f0c5e02521e0ce7d1cfd09b620d8e8d0aee09bc3da87b7079e1afc670826d08de21442d988531b650256243841b103a170415f8db50e121c2c67f878b1536101402b8fed23960254279825f02ea1824274925107821bb442146bb8d6a49bc62f87ab0e1a0c9401b86bb04263f5453246bb8f561c2467f86bb2396097c7468c0a8d772a149078aa68d6b18bc01446af88361704956807d235a09c47ca84e3104615f46c38f3509122054739837b0aae13d60cb810524d1111e2238b8a89c7106c27144e59f2a00a2223c44717f5138e13888231b0e138c79a449d89ca49a2223c0af088e100c7b889f4888f186c4fa862f016e14041388d8702ea3e5401e8cc303161eec7b6870f0e161ce43c5842707ca46cc3d341838306003a108c49d1fad082e1098fd4838f015c0ee418580ae1a7a0c1c18109ea3d5a007c397006e015c03b84f521563d5c3c5878d0d6a060c0c28771064a3f241d48fd5088e084410581c7001d1a7e24e8d288d37133464c467f826e05dc20684f9224a198639b87350e5e33fc3ea46579b42393a328c4cd1845183e5c3860f13e5117622e8499087a26e2325c44b1c4d18e611989ee8c5b0ea429387308c43095c2f5461b899a2faa0a0c141166d183e11e8bd48beb133464945ef899a27ca2c9c5c11d223c842c945d38806101454743bb8f1636f41dd4595a1a6025c36492a28b27123c1db90110bc5163e12890d68b1b120c0a08fc68adf123c2b744fd89fe4402127c27108463cd4411807d0b8213f42f1838d09620dec1db801103c1000e12787d70006397a2b7c35710a2347a2aac6ed11d9151612a90508a873a0c1fd453b8a0a1a6c25245399c5620447bd453786ae20f228bc3890a0a06d227ec42304e217048d6807d1e420ee404b8d6305960b0c18944a18b82391c25085e889b713e481b44cd80422fca226d0d30899128e5fb8bf517be3c5c56a445d89321f44220802e889b492c24c863f0ac910ce35f850e88030314061849887ef01fc061802e87eb482c304413d8bc620441fb86b6808739943ba8d310e521dbc67e844b00863c5c09e8a95103e291a1f5c53104261dda1dcc07f1e120ffa159c04d01d2463c15943679192165446542e3a00a178c33284a085b31f44017844101910a0e40f86c9031248b400e812483e72f141198b888393485c61782131725042e0f9882281a300e479383a8812f0b1c6b1882680e73c4458940458ab6347a010c6290802011401080971c2600cc0399155084d00860688021084a0ee408591810392042c26680d100423aec16c82830042034475d84cd10910b661dc84250042034470b863505b1042e0228f4f021507262668cbe8217072431a810b16562bbc74c8a3c839300840688635021610941dc82e30392213a171c4cd050733046188e99152d042e26680d1008a008421283b90c6a042c16c8f4f05050b660108dab099a034475e8c3108ba29ba085c4cd01a2011401082d91e9e014421283b902150b66212913c85070144085cb21021628f20f7cf7b1d11072e1288d1e81e301fc07841c99c3a3d341718247232503c6061805104860ad4251914f0a923e9204bc04500b200840e284010e121c343858cff0ef60c9468190191b620a242c9809680e701146da803300b200840e284010f121e3467f83251a063c7c6d8806d050607bc07883671f6a0b64390861b00e503465f080450eae01147c284db05020724022916b008a1dc433885270efe19543858fe7046200cc02c83f5093601d401081c508020e647c185e522c616ec27983eb1ed6072c21980d119da1e5c22644db89fa136c31a884e89fb3e1402244db884a450402287710ce2149c3858fe70462347a266d1d3008907260228021038a3ebc7a181c8899703cc76e44bd8c6a18bc61d41ff83fe1622251c28d1ef64372250c8110d6d0fd61fa8be088db08e45e9444984722f6a1fac04510022fea1f4c4591ded0ef622b831b0a85042e03e810a81db1afc07643bb89ea1282171c44f1cb90aa600a8ff0837b17140de41f184623e3a010c62f004103f6293867081eb0dec9164021808a03f4140802104d603d40e48fbf10d9072620087090e1a1dec19287732032382c7f4877f0ce207c416c85170caa14e207ac0fd004200a401f807508020e644008e9900b245fc3a38f850f0a3d3c1dd870b0ee213f43bf86711c9a14dc0e480f50df900865c5802123a62fea06bc0d718c500865ff87dd055208fc118802105c60ef47b08c00877b0ef463e42e381fa0aa411f802105c61abc0fe43bd87f6296a171c2e307f62a047b18f4f14690b8e14082e31ec63d3c43242e38bea31fa154c03d0802141c6ce41fd83fa2a720e6c70b1eda30c208ac0c301d103f631a8bc6817b1ba40dc404593ea00861fa80450a7601241229049004101161de82a907ea00840af811500f602041dc81cd017a) (ReplayFast.packedGroup 6 0x8ac0c1844704220744226815d15a2052446341d184aa247c2f4894903a224b483c8389126908463178c1e830714040a1807b1d5211ec01b8255210617040c186330422149c9528c0a842309542f241838c5e1e940a48aec828701ec754841b04aa170441a8d1f1f3a481c35685770afa159473a8647009610e418b83c32191003e00784cd17da02540c181850b8201ec20f83ff08f6207c24f800f099a2f541088635168a050c39242118c6a29b20c2c5c100f6107c1ff8357049a0e920c1c49f001e1334292818517da025426685c1030615348df90050d3211145f783bb2155060e2668a5d17de08440c18c16830b06145f64525899a003c24f8095049a347c2938525193e2a342988ca10cda1e746374531806e084c1904525812a09347ce8699099a003c24f8c570a62174c0a785030a4a164e5478f5916c914c604a824d1f3a1a64266800f093e315c0e081850cda174c0a7850309ca14964748d9089cb2c2c3958c70830b29745f8818517dd127e31a84cd012a003c0528c2288bb18cc5f84401984a30a460b8657184d04f603d8ea90836170409e8e8c87d701ec75483c5883617042bb9206875b341c83782fe850701ec7548495092e106c746857710a209d47c187b505fe022c141415382ae054a16cc06707e9003e29c800f01690afe4a7894d0d9a252a100c3e31b8904f62bb825d04020fd2007c09500f6106c09e804b001e164c09e809500f6106c0078f2100323aa403185c10f3615f492c8682801f04f415f809500f63aa4007806300960c5c20d868f0c7614e412e85c1176e182c16c8275058a0e2c286867b13890afe04a800f027a14e4286807b0096106c7548063062e2044347863b249609742e082bf176e18142f387d1078a3ffc1d689a11a82417a18bc41b08b904f604a807b1d52003c031813d04bb106c2bb87b5079e1a3c93c413d812a003c29c807b1d52170409e8019074a08c412e89c907d60c5a1d2c5e51af22d4212ec22b04ba485c1098bcc84bb08c41c8825d0a4e1ddc04583911826230212ec5e30d6e196c04588c10dde232a09ec07b1d52106c2e0844d027907060238157011d054e031841b074a125424b84930802011c7528a031a1a338a007c0950a720b8c2e0807b1d52125424b8493022e09740e0852710a208ac0a984e50cc619a42f38231001e111c5f183e3128e127c49e44e582a6025403d8ea9038214e473a851b00f63aa4249841b0b8212541fa82b7859611d44dc41538a72025403d8ea9092e170424a81c110a2149c171825d09261394331866b0cd2179c6f382310bde054c15b8633029e3052272c09500f63aa424b84950382214417183a5a4fa39d215bcc51028e2bfa0e0c0950a720b8c12e841b0b8201ec7548493022e178c7c1823109ca070473a8665056e48241d2862f02a7314c640815316050e960078531074a12f429281531cca422c53c45259476084459144e58b8202542f1807b1d52124c29c841b0c1e199415b862d0c5e211c25e43a5987630540a98aec85c7106c2e0807b07720b8a12ec41b0b82025403d8ea9092a125c24981170a7211ec12e85e516a2149c42886630d3239d428d860904be49f427283a5001e392c53b823314e1111e90b8213183d003e3bb82130eee485c0078b9684bb097404a841b0b8201ec75484930a72482408b862f097a258c3178635001f29cc0078c408383106c2be852503820fd212ec09500f63aa4249853908f6106c04584470c1e199428882b704ba18b6746857704ea37dc3da425d845618bc25e85010c5a0974463462d8a023edc463921715d9183e24b86b6888f025403d8ea90462170424985390bc6149c22385ef0c1e306c3198c808c1f124c29385ef006e183c855878b0e7e2f94109909b0d3d183e6438633183917be01b877721d20a7a29cc09500f6106c2e0824d1d522d444088d790bc913962e083b9092a39d4428851b0c12097c272840500ae343c38b87191b7a0c946948c870fd63202272ca83150a1e3c3f543a5806e0ea43ba8d310d320e943f5844508960adc5918d931471138e20d827109c6361c79a84c586f63e1a223c54b0a7e0fee73a8ea887834ab45b442bf8a72178a04ac09517e502c63508653070e05d48778328812b133404a8ba7012a27a422382bf07f60254058920f0b1613945c242bf812a09b63178bb0849f05fc0a584fc812b02542f78095088e093c1fd80b10aee106c3da85c1104e204c00d80251d1a097c13689f90806273402b8fe519fe1e24844424f812a18bc4fd4095888e025412783fb057e13342e0858b0782100c01b84c50c1e3d8411886ba8c1f29f435a8c16898b100c93784fb098a36721e0c403006e00a47508bc10d750afe2668447012a093c15f83c0898b08c411e8f6118990f062e08c97103a004c0128bdd237e153435586a5076e214c7ae42bf87f6162c01b85c1005218b2127c095088e133412780370c5e0afc31a8c28857f100c937860f0d75093e04a8447049e02c4266807d103a309c3198ca6849f0afc04a8037088e1334937860f1b6a1c34192824f0d36084c7ea8a5c841700dc547820b194d093e03e881d049e31c215fc095088e13341e082bf01610f06937860f1b6a1c343b990c1194e13140144095888e02541e080b08d6b015c740462d9d422f046da870d0ee618b21e0c447012a))))) (q (q (q (ReplayFast.packedGroup 6 0x3aac09790830a8e156415986990a4e09442718ebd0cea050c22085c10836481c0ca89c51f0e01cc0eb83c320aa244a0a1d0e109fe0af2016c319001e39bc0218835205e1f3c75484410059023618682e2805b003c016808d02850c660078e6f0ab219d2186c6f30aa90b8e47b86ef11d50b6e6b28d4503c9050e0a1917a857b2c4465a864b18e9010e15e804305b602d4007855b00f63aa4129841b0b82179c408902f087a49a216dc00f057a010c03d841b1c6a20446bc42bd8086407c00742b380fe0fea151c43f005d09c637686f3135d097620d81832235095612a828b0512230212ac8bd0526236a110cd0720de0bf210dc21b13861bbc4d5421b8dd21b9c37089a884231bcc36d89b284171b3c37389ac83e70c7c46e88e1061a237a0e8c9951d5a265a0e4c37b0719061e01f8d8483070dec1bb860a82a719946af4043808602da016c41b04de02bc0168d86828709c4057413d91ce1bbc47a411982320d9a08ec8f70daa23ea08cc59b0b2e23f204ad1eb21b21ff437089b0811b088476681d680e709bc0394043808602ba039cf3506de0a8a021c00f1d7a106c1388d871e6a0dec02184f5001e106c1388f351b0e3af424e4043801e106c1388f351b0e0dec10d82470316382411082a305b614447c38043001e086c20d82711b0e3824123822105463cd41bd8ffd030e26dc0c586c91d7a352415940438f5e05cc405400f801e17d404a807b0b82106c02180730aee1ed4413881280e70254021807b1d52122c2e08e1b00e6420c12a81690d6244e40468303011a0b041b48d5d06bd02361ae835b05be3572039c0430b8202540398e1b0ace003c62d8ab500e6023400780950086159c03d881d023a0f02046c095001e316c021815d039208ac03d8ea90912122c2e08e1b0ace3c1c3f79005109a0e449388455057a24aa039c00f012a010c0ae85c11c3601ec40e8ea9011a1fbc5c48073039208ac1f18037167224c408c8a5f17ee10344b44073839208ac0398b39023b297c56a811d17ed01ce0b28072811b0254021800f18b605740e4822b011a07cc4268391123502360a1809500f63aa42e080431c361fbc0078c5b02ba0724115813d012a010c2e08e1b001e05740e4822b07c6018c03d857f204e3ffc46181c3087e02340174143808602540b2807b1d52170470d87ef001e316c0ae81c9045601cc09ec3e3083601ec2e09027126237f418c894680e70f8c4614043812a01ec754804300e609541dd4073812a010c29c807b1d5201cc12e8063027901ce03d8ea909260faa021c043016a02540399083001e010c0e4822b0286082c288811109ee2c3c4464143812a003c03990830946074404a407380e6010c0a98095001e0724115807b1d52106c32f814306ae123c1d2884d0722022c46041438a1a050a0a9c00f00860724115884d07220f8c4994073808602d404a807b1d52003c1718072828721341c884f7126901ce24981530945010e0078b89012a029400785392106050c40f820b008601cc5ab8f0115f501ce01b8d9300e632da021c00f14fe2a4c0218a32801f13340c1800f012a08443f3807b103a0f145f7863514da0f7602b9220878b17042a287e700f620748da824d1efa141c2c983c5062f05fc7ab4211899a060c5c38095001e0c5c2668095001e060c10883dd0c66060c32843dd899a060c5f8421180f6207405291b5049a3df428380370422084c2c98321078b28c43488a448307025403d800f103a3aa41e28182862f17042a241838c5e0254007815d0c6a2f320aec07b1d52106c40e85c1049a3e746fe857d240d003e04a84cd001e060c841825502ba2ea456380350c5e2ec468f83171ec2149c5d590cf1741057604a818304aa01ec754815d07770c5c1e242838d5a17a2136c10d1581060e266800f03062e1a0c2c69505fd060e04a826d103e0614141818302790e9603d804b1e0e1282141c00f04da02540c28bb10c662e0a136c09500f63aa41e2815c830701ec7548063050609720aec26d001f060c04a800f04aa057418b84cd0c5e2fc20c1c00f02ba082c04a825503060c5e2e0807b083e15bc1ff420b812a170403d841f07fe123c1ab82552106012c7238f072385060e0c18cbd04162f8c01b8d93152d060e04a85c102ba207c00782552106060c105862f12c60c5c31a917116950c5e01b8a3b1caa2bb2105c095001e05740e8c5c100f6107c1ff848f06ae0954833857d0c8e1ab42f34183806e170403d841f07fe123c23d8357103e09540528f9d0d5a191c2be860509be1a0c0089283025e18bc28187a5150e3d6c5ae415d812a003c12a84cd006e05740c18c9f080613ec3178ca11ec2347c63785272391060e0ae8095001e095426681831ec2347c2938bef254a2f720c1c15d012a003c84184cd0306012c2fb81d1041508466538b670d222c32105c45d184e2b943488b4483a3095485d812f014a3e7434c85d31ea21e2c3c68dbd064a1fac105418382ba00dc04a800f099a0f740c1822b0802083c2888501127d060e12a9083014a347c29384e50f3a29f40bf8f5482bb0254007815d009617dc03d8ea9078a420c0c1863319862dc43488b188307012c2fb807b1d520f140a190830c5e310457686911695057604a800f00f63aa41e28143097a0254007807b1d520f142888501028601ec75490830b82) (q (ReplayFast.packedGroup 6 0x107c243803902ca257427990030a7a0424895907301cd0f6e66685471769088e8d8855504e63df420080390ab2088c01382b98a0e400a111c2731efa0444202840100720e8c21286250ac6012482590490ece088c15c8527075223fc3b7810d19fe3bfc55b42b983ca0ae42d985b90aee0f6a2b1cf7d080a00e42a38ac904da3c0480188ff165e45542ea815f10e9156601c8559074e111458e810d1e02400c89f8b748ab310143b787790ee633fc383878d1b96462c75b45558c2a3002139c4fb014a29842008bfb09f609cc8964543a4422c5a139c27300ae43847f68f570f161e3493d905484e7150c20280391eee05d44518dcb02121c5c79b82728a8f101429a8d2d11fe1dbc3b98cff0f1a46322a1cf5b167513ee212840109f627d4007916a8a77084c5ca440188022f1a29cc577083601ec02381651efa1f6414e82971bba181c1fc85c90a7a1f1c50492d48a63295c5668f011665139601b802709c914961ab84f707c513962028e051ec910fe51a8a990d222922200cbe109f610fc27286250801147e165892889f713ec6014511a14e3012286c45723c9142e6c488ce87c7233c714845b07c63dea281c63d1ad514061239194897b1a4c25e41f38612177c0f944fb884a466a27ac55709e90bf617f869305f913de2298ee489eb3a6c1dc43e1809e38ac1d9854d07c110065ff83d387a61002272c42509c7003c60043d3883e0f4c57a857708e611bc3b58605104e1afc6708e190b6910061e98400899b124c42544bd8d2a0ffa251c49323b912866808f1a893f3a943a480e483e307c438b449d8d3a30c224ccf8713890f261cb8fb109061c4c15942a38792158c151403d807a1832242c74f0529120679c808688cf04345734463821a2bf21d2c383074911660b0848d08b1117629a8a5288b336e43b490c3221904d62068485026a19846e740998e2e02620e3c40d038d111e1a68124838f00cc0e3443f80422faa213c10d15a5100e0108ad288031dac3f643fd803a03aa1fdc5b1256216e21f5c0331ca10f8e6e8897487bb05dc6e743cd88b2114441643c58aae178a105c20b138e26aa1e1c40f1dfd02ce00780b317ee187466340b397e618d40594179971a0dac6f54147a0d21b1434783fe816705e4059800f0c3a2f4430e8147014a003c4fe43a5821a15e20a3c00f074a144c8ef824d1efa187420184fb07ba28fc53d8427021a051c1c3873a874b003c30e8a1c862f149c90641798a2202cc27d800f0c3a05e403e8317074a30fc50383c3182a0e4442686a1135635f44e2865b0d6e204420e802118550f0e841872b15e10e9630e80a514390c5e0bc861d141e029461041798c3a13ec0bc83a5062e29d21d2c61d09f60e9420184fb084e1e2c3c48dbd19fe429c5528c0714f50e961258403084e1e743c4852719fe17ac8538699154a273c7de9083147d05e620184fb1516283c642817f1b961c6c39c86531a0a31548418b06816702cc1e1800f0c3a0e9461c861d007e0f1420184fb001e05e40a58d9b1f5d05e6010840318b210740bc842716aa1e2c40b8af8878b43c429390e8874b187431780b300fa0f0c27d800f1842323c0108c7302f200cc20e8b61074a315440b838702962c1c041810d1bb10e9635890f102c21f9440d40b3810202cc1d2861d0786003c1e28a9f17ae093c0a5921e878b18bc1cb861d001e1ac412590ed21e2431c1fe85bb1996206c3f2812f02c23ebc38487bd16e90f0e30e800f18fe003c604803f08063d221e0d1331b690eee3f1809483db1a840f643a5801e18745f4437f9a760252141c65b05060b6a1bbc5c30b110d9e1fc848b091240bc2f141299cea04a217ec18505fa01fc1ff4221a26a08821b0c3ef240d0d7e240853a86bb120c33f435b8fce150a196c58b06fd043e326810e83af34ec0eb42118dce0842105c6e904150c7e11e86388397153c0e541a588420692169c65905a50c6629f8900861b01348ab410f821e3e820b3c1670c9d0b8e163851e857b190c95542b380ee1e1a158c66f1205063603f818c850b0fc492d42838fc6344411281e483db05543d3415d85ce2062085c63d0c821ada057c285065a24d2021c8f30119004e1548cfa801f186c00780130086106c2bb87b50d0a1704413854f0a8e02bc3db81ed0b661f8c32d8ed324ce191a057c41b0b8215dc3ef404380261704007854f0bc5004e0578013001e151c20d85c10086365c6fe4043801e004c05785c100863b8405b4043801e151c2ac8e071d52208c02140af8026057435780ae816b1224231404380f602ca016c18b06c1004e007804304a217042f2802d0026003c08580b484e3123c4c1420185ce163a0ebcd6510d60792039c6e704e100b602180130b82003c75e8547106a39bc817855908de14dc00d82008027004c007804304a200b4755834d1f3901964ab86d10dc62562016c0b70026010c20d85c1106a353c96840138a16004c007804304a2151c2e0807f1d52125424b8e75205e0a0a009c02d001e010c12885c100e617a435686a705b6004c7548499087a10e472e83e31b8a00447d280651bc20ac494283cc8027004c012846703ce4a147c34073805a003c021855b03ae1a9c039902f1d5210f493480b483af003c021814384a23e72039d06d0f9d00b6285800f1cde010c41a902f005a01ec754847b1c6a) (ReplayFast.packedGroup 6 0x3aca153c67104620a9a230c07f091a0ffa208c97b0dd225ba1fac3f702e10f362b3850e871f01ec00784150b820ffc7f185e30d560e3a15bc00f082a170403d83ff0156059424482b707ea15f46fe83cd098d0ff600784150b8201ec1ff804702ca20a4244848b095610b4755822f06c2178c428851b061a2d4c6e2866b07f90fde2e08d1f06a6178a0a1c00f082a17041d681430b290f8e2e0800f082a01ec1ff84870ff20ad621c82b487a7198c28d856481171704007841500f60ffc25a808b1f390f161ef814e8363003c2e081b1015903760cd887101ba22da134c00f082a1704274826921210eb695180971f0d0e3e1ff8fcf06c10c561ea87ec861b4a8c3648361058e358a17dc04f08220f448fc83b508a613d2102c48d00fe0ffc1f48204856b40441e2846083071704007807f082a0ffc24b881f0186055c1d68182854f149c68f41af8a4e39ba0c1d10703060e3a06ec109035e06a2059c0b302ae03745054299888a47e20adc177026e378c3d18516820b04140ad426f866249720d4c887122206a445c424d80fe490a121cd8120fa04b2110c3890d3a445a0f7c50912b9064e1ea819319e1056e20a807f091a056c0618db91dde1da440482fb218614f4073868b2221064e20a83d51bad0416284841500fe0882079c4870a12105422b8df30fea3ba433187c501e6139c35f8e0e81e70414153847681db17242e38f7b076d02963e9801b0022007471b84730aee4094052860704de0a6407986730b6d038602783d724d648741d940258b9203b2011c41509ee07bc1f180f104860ad40708525049a1afc09780250046064c1fb84f0820707bc08189df01c10a5e20f84cc84430d5c246807f0a7a4792070d1f9082a0f44070842e83df0f448fc804f08a60f4c1da40b981720c320f1c5c71ba211a40f740e188a60e5402783e31ba210cc3058299052e149401281e3206a038411086b906290f4e3348415085e0f4c2b08dd10a36181428584d5078d02f605e85d88877005421d4103872a47e4081845307c50df60ba837c8adf34cc826449f893605344e94127838207f484180dd0826158a06ec0c302ae011c06e849f1ff2430c0934563a10613322aec04f211d15661c48f968aaf104c0c6439b88260e6a0c2c4451bf1049e0ab80c3024e06148834507a43638ca21dc3d724d60ecc2a0855108c210ec8b241b3828a06ca24ac495092e40bc7c143f79a8e40d2034c07f00d20fda150c0790e2e3d4a14dd0990542141a06ec15701b905e614d81788207190c08141d983b20fca285c3d10a150d861fc836083fb420c0fe40fb81f61ed22aad2a9001d1526054800e829f429400740b1829e02c22a3c45512e5037603f80dc86330c642f245338842175a297c8110d650e5631f863b08b6233a1c1d0a11a760c8a034c0f900d10a8684c805107a20a848098dfb08de1574230430790a21792119c55708b638aa0d8c4e91c7e46fc1ca824b1c8505a60198f6482bf090404440fb882a003a038c9f5080601c40af848d01f6100c0558b8b178e09142a1411b870608cc14a4071880601c408d8b8a8263185c600411b817609947be8231041e38cc38e875107120a5205dc0ab178d01c62018071023605a40558ad703622d1c05d81311d963fac2228df91865046e055811b15e614bc573411b823606c6086854282372d1c5eb86970e460f0a038cb2f159205dc1e1810d01763b2c09887170e363fac22280710e5e1ce45d786e5023606c46fc8307224d03ee7be80fb1dda1da42848fc3067e14ca2a1c03700ae083c745453980721c52298cae71e022d1a059c0fb082602ca297c265041e38cc1c182331e79142e20883cb23e60044809450788220f446fd80510542404c2a4843708ea0b2c2c18fd289f7249c149898e89d30f5c87244e58a123f0a200c40109d100860108cb2894300845fb445d80422fe221fc021192510960108b88880b0084548440380422fca200d2c709cd0fce0108cae87b7008461642b98042284a057c0af05710a8e03e841d054644621cfc4ed09d6123c248850a854747341518d3f01b50ae615c895e8737124c1ff42b99de225c2139c6810c05093627b849107c509262bb841b1c6e3f4c23a4245821a2b5a111d00102ee12820fec15f1d560e6a010c6350041035e6608e69163902ce246815b1089029620f846f0aee1db2010cbc70042029427d40218802088c0108425074602ca010c24d044646c4139840107460ae4124824514ca1e74854852f0f161e340388325004228ac0868eb1000a035a010c02114ba14e40fe42b9880209cc8d88223049a3df415c8049209210fa15cca650f3a117454e40d794a614d406b424d844646c4139840100ae0e7c1268f7d24422c5c01c810d05710e7e02b8223236209cc2009221181a0fcc12283db00ae488401086150a8e18945c3839f17750fce02b92211efa0f6c024904907e63c045b743f380ae150a1edc057244200e41ed810d0f263c0480186ff09e61dc41d384451f022dec2a38b3087b7015c9108b250a8e2b2a1cfc5391761088e530840104e646c4111824d1efa0f6c0af83f3250205d47ab88a309e604341cf841908050f6e59d8f0115ad088e2008273236215541118249048a1014243803907b6107c2838629004e400c7b284f302ea1ea417e910b09ca14c2283c07b06ae))) (q (q (ReplayFast.packedGroup 6 0xf5400d922f00d20a04056805d23ee409427980fb0c0e32fc5b9825f0ab101a627183d5245e15dc0528c37008f409407d401b8006138c1ea8e3708d2418400d80110076092421b843d045e3aa450d8cc502ca495c65f402b812200ac040804700cf0a040564047978e09ac015c3c7080600ac04780690076011c1408003012241842bb83d523ee0b6400e80671c6e13cc2e485c701764094237860704be09dc7fc86471d4a04bc59d8389012502ee048800323ee13cc01d819320aa058c59d8bfd026a2f5a047c03b00060174034cf2917fd01760ab83d523ee064c71b84d71eed00ae2c783c68007000c0158beb20b2023a001c003103e30045f5802b0806000c5f080910076033401d8493007e01a402e840b17ae052c120815f1d821c440ba875f21aa0bd4153406980ba102c531817523123b02001c06900560244082905501763c7c38b870b000641747d7812a8007024482a8f1f0e361ce438b870b0076056c63e8c7916b204cc001823102ce093c627415ba0023ebc7f38b73029608c40b38b4e820b01a40158403082a00ec04880cd020a31b464b826119290416095803f02f60412095cc7d18f207c463b410580ba102c66281dd197d033603f8415020a12342e083fe80d3024403490550056023c05dc0cd18d9023e78f87170e162f848008b3a80d300ec20185cd01220414015841517f601a46368261192d01a6205805d17c22ff401f81dc805700ac20189f5007607bc034808f0176100c5f5807b06ae10542058c010b820ffc16b847b17f604ac0bb8137042904ae20a85c116b207049028b2e8177100c01d80ab186e308c0ec8b472106120c09b81ed17ad01a6047802b080600ec048881f00d2286a047c02b13ea023c048803b080601a401d81ef17f6056c59d408f8176100a034c04700f610540ab80c3092606341cd8297011e04ac2e3833701c6488c0e18068805727d40cf83a7078e0ea4201803b012200ac63e8c7918ee049c841817f09f22d6409a8c4e80570ea4201803b01220f9c059802b18ae325c64a835d16c500ae5fe809120aa3c7c38d87390076100c1f3807b082a30042e083ff08f600ac26d8bfa80573c7c38c83250e2e36f438f840b00ee31745a784f9005605f409b8039240a36346f484a508d61462059c04701650f9e8418c00878f0e9c5e343a98076024415b8c00833f2fac5f083a713ea2ff40bf83a90076011c0ab80c3033d0ea678f87190eba0c9402e840b072e2f1c59d8f3300723fbc80c8fd51b1a11ac106852c874f100c1ccc0ab13e909861cb8260817302040a690bd088a02e480e42a78296154a131c2711a3d07c627c81f082f7003c20a85c102f507c60a6805d08160e6403b817f08fa3b1c0f8848084c346743ad8cff22fa16ec2b242478d3a141418e4243881601747574221a42e25520f6c1770816198432941c1a05e48320cfc0571b8e3c7a0c2ce931cdd060e2b98e7482fb0e5c7174151a106011c0e08253030500ee01d8be0827313e4267403b82fa061401d8139103e2adc01c800f0b82416c0bb900102a238ec3878b150a0a0f9439c87a703da145c34c8af308662b9a0bec185007604e440f8ab70b82003c20a89d700f613a41ff8b1508f605f4573822116120f1458c83ed033e2b22110c13702ee102c10ac6610a2d06ee384876f054e36d20cfc2712419061602b8edf007604e440f81851e023c445b64185903e17042748f0113c104e656b8139030904ee1238494827304ec02b803b001e10542e0846102723ebc3848cff19fa024482a8ec707ce2dba09dc13b030b15e47888cba82fb02ac007413b812200ec00784150b82118482a8195022204ec2c385450722043442688848277003c20a85c108c243b45eb80ab142e04ec4f0417b9f963a5c118876f01fa347a0a8c0811d4242f40b58184819b325c91b8b6280772f846008ad700762ffc69b87790e0e1e4a01dc17b019a00ec3878d3102a21582066c17d02f615fc06683d5245e2fea066cbeb019a10d4734916b186105f60bd808102f905ee201819f0b1615fc20f84c9012208540bd81bb0aee41841ea91f7204a0f1c00e806709e613443038243228a2cea0ddc44b184604340a481ba842b100c2bf819f0b1608545f583d5245e18ac6184215899205ee2f6817a833f387c2bf8403033e162c26485ed0a1202ac8fb8a1102f7102c01c810d0f263d9437f86fd02f61dc467f877b07520e9c6818fef203214a42b841bb8a0a088207bc0810b0d033601c90170e1a0c94384877b19fe08ec02b80770b223c7c7f7826304c203dc1cb823b1cda39ac37c8d8f019a08540dd457f8afe2b5a2c7c2810b0f0244056457f8af22ff20dbc10d02fe429c76781b68af300e43d04565881a05fc27c847d24fe3cea2b0c44b1e2914f635884b11cba095a04bc00f082a17042a692a3012e0e32292c6650e91142e94f86dd0daa268a27bc00f082a1704929860489eb428469d900489d301ec40644cd8c7e45e225ad0a11a7616fa24bcdab228506c62ae81b08917170420a807b1d22012c1e89013085e161c1e682b48867092c7ce43fd87ae429420a80e10b9210cc30541e38ef63a5c7f783f903c50f1620a857707aa0f1c3028fd31cc50b6620a857705b24182052c3d523ee0294287438f80fe125441842b7856e0ff41c783c4856f0ff415b4473835e) (ReplayFast.packedGroup 6 0x417401980570046103c0418ec10e121dec0bb813717fd029601180a50c26008c66484310255029601180f10175024e00d807f0736124c02784130046103c2f68dcb02ea435427884ed1f82041c6c4842d0765008e00d90070102057c6018025005203dc049804700ae00cc0528cbf004605347b78c9b0e12102c7618cff1d8236545b9817504be01fc24990d514c60ff41ab8d0705fe0b8c30340a5a3f603ca049cc0301ee00a475e801b02be170404990ed17ae03440a5922f07a209a402b80870e121c3405f8325193234a45d3409397f6300c014815f01260f440a784f30036207c80380331eda1c3c6988ad716760a6488a409397d6300c00d881f0122057c01480f7010206c40528ebd16760e745d68213012503ee7b78d6f0a2d029664c8b71073a32f2049cc030036207c0af811f192a300c0af8ee7023e0502033c24119f20592023cb1d004a2c6a00dc01b01f636d200dcbfd0036011c04984030f86019c5f091f523f602946648c9b0ada05f2052c457081e090411f8bd706362e2c88e810902d2060459d4067808e2f8400d80930f8600cc02b8067014a30044c5824117ae03c45e340a5a2ee3002049c01b008e1f0c0498be1046615748e08f6309420f8421f83f308a63a6c05282311c7d029620780771b6a1f24384877b212a17e420440938126011c5f040938036024c2018bfd0bda04e41e880a50fee2e9c0bec17f0485029600d840317fa04e41e880a48273006c3e18da70126019c20182fb01772e2c052cbff208e2faa049c01b0f8600cc02b840f1d76024c25081dd07e5024e742801b0f8614045ff803301261c5409340939db62f1a033c03300cd011e0238bfc80cf2fec8048b3a808f011c00d8bfb0066015c20781dc808f2ff48038ad70036011c20782650f9208d414082231676419404884591715011e0bf801b081e38ec0a58bd7078208c42f681390e2e087c8b58bc68037006c601402b9bd23ae46188ebd1759006e01280330036331403380bb014a33243618c368037020404880ad0b82056c0148415003601fc1ff847b012202040be81b100ae401c75e804701262f5c01585e30d321eac384870d0e1e33fc1928d310a22055425384451c5634a458c401b8122056c014808102fa06c42e084150066006c82a819501ee3af40498213033e092c7ce8d1f0a1e0eb41e8814e833f41740408bd702e208f4459829d116905f6048817c832705b42cc418d9bfe3db20c2c50f029d05f605280ac82f700a4601416799923c1464d41658b7a090468c4163804a30020afc45d02b70094271413b805230dc5a38c1918620f2461c41399b9642142078cc6826f38945b14135804a300a095c6111c8a326a093c3d11845047e20a85c103d5041610b853a820708e480d40cd80fa132a05cc20f006e0c943a0909b2431024e0498bac814b02e405280cd24de2f5c0a580d1010e03ee3848cff214e2ff2068c23d171503360128cc51766015c7638719064a02ec6948cc88177009402b84e3005247f48fa84f3004e06cc58d40b9804a0e6427140a5804a00a475e8c008127071c5d7408f881a05fc09c90a680d312ac864402580d200945c58f990e1e34c411f808f17f600a420180930c462ffa049c14d07ae47f4279869d1e2a424c18e402580d202042c380290806105403480810b9a023c5fd81c71ede015c5fe87090f62008c1ca8beb004a078a047c069080600a42e680570066023c5fe922f07a23b7c0798ad6811f00a4206817f1b4a3b0456b8133077a2cea034c40313ea02ac3158bc68047008c081405d95ce089c61940478056092c68f403b821a0e24927402b8b820ee2014c00317c1006e6618b71201232f2001c02b09c6000c00d805d0052023c01d85c124a2207c0408091015a41747d7870f0e7200fc040804700d23acc773852704120fd408c406996e2120c0bb85050f4e194c34c843317ad011e65e8e7b1d6606bc5d6403b8aee011a014c05d0036020401584e3000600ec0488509090e47dc8b186ff00d2396c056802917ae052c4018eb30a4e39bc5c54069807e33248b58fd5042e30da02ec02b00360174033803f000600ec048805700d2415482e8e3b1f5e1034384870d16de32ec67f8cfd064a3f7412f8e8d198639ec5d7806d021202e2034c0030b8200ac271807f1d520f140348cc3197639ec0a68baf1dce04ec10b8c3280d3429c67f81ba80cf33140e38cbe80bb006c040809100ce000c01584e30036024401d80cd00ba170418a815b0e1233fc0349237198639ec5d7813308e630ca034d0a716dd0176662923716e5006e01584e30006106c01d801b00ba01a42c781ef011e158c8418bff0072085c7ea86ff0dfa36f467f8b3b1dfe2fec3d68bd6811f00ac60040698056006c02e84e313ea01ec0558357186e30d42e082d707da07045ca405d803600ac271803b0122017404780690b82049c84182b700ae00e404980a5042e0fb40688321062e2eba052ccc316e20d746304093807232f43618cba80d333140348cc8811f285c50c806980721b0a02ec02b09c6000c01d809100ba27fc61b8c3300f6049c84182b702fe015c853840d1d522d1c5eb81d90e2e1c6c23d8137023e13e46de87392076129202ec02b0036138c0558a1b142e286401c90a70e2e0c843b88213030a27a200dc02b09c6000c01d80910aee)) (q (ReplayFast.packedGroup 6 0x30e20180bf8012029c4fa40bb8012100c0548bc6816701f41cd85fd01b5008621680208163100c0548008815b37e421b8f0e815721ec3738880807b196c359400b86d20ccc17e4007841e043401a8235028a00f4388870d0e860c94393806b0016001c22281d30a4e16fa052c5850c0d00de01b86eb0dbe256a04cc41700fa0fe4142806709e1024e41185c10a9201f402080971a3e14f42f1409185ae4aca047d2250011022e07782311fce457438683f90ee603f42f1408382c20bf203fc81f0d5a060c27b407b882e01f40a34079a09a34cc6c840779bfe3efa038c1431a3d01a62f1859d0129017620b800880071084209800280b70f440318051054637ea025c3790719012621081bc808f41c4181837301450106201803f814e002201bc93b0da224e2005c041041e0434792800a80570e246b640298cca14ba012c07d1289008626b8ff68007000c202401b803a0044071400b806a0082004c00314c1001600283fe8007002400586170005002609a80038012000c01281c5003602440388c02801300ac01f80090156000c600807b004a0714048808b005210542e0881d23fa159c85d84610a8a08ac0ca90551fea213402e820f120900ae0018c01001201ec01f842b085a00ac01485c100d23a42015c003012200940e2801b007e01c428484f3001202ac6008c39198e429c0db871b163a1ce484181fd16760f7463240039802002401f8025000600dc0238029082a1704901848b197a325484f802a808f011c01f8009004a000c055928b1861011e0018cc0807f009400183f302b6117404881c5003601c2012c403004a0024600803f00062fea01fceab04a60124055904b1efa4124045803f0c3e14c201fcc65163a2dd43968c38804b006c4f4803f176601ec0018bad103a009201fc425003627a40558bb3007e011c5d78b950ace06dc564404780062eb201fc029004b000c00d8091175a01c45da40238a5e20444ce4021821a0362002c7ff00ce139a001c00518060024010807b093600a40b185c12106000c1ab8f21200a390c2f14003801201ec201841502c617041ff847b0052480c048802102a2126c1e6924b029e0f4491c86bd011e325c0b18403082a17040048021015600a40488151079a053c82a82430ad6182412f8e970e9a01ec1ff849b2496480c1e892390d7a11ec8418003011e317c5d78c33053e046a010c021004a300400480210052012c201841500f6126c2e083e307fe0ad48098097200900866018005800a002e5e3840301560022002c131000a09940048e330a86083c38e810d0ea2046c56b908317ad00165c5800380062cec004840301562f1c00484030156001401480210012002c132840f000a094c5f0853900462ffc2dd8e48801705ec002c0030012100c24d800b00b600142f68025008e3c045b940058936100c00480030016016c84c829b007e01dc002861116e101de58e8f0116e9019e248868d07fd016e84c82531d5609fc742855b1cba05bc21684291f0649d42f59011069a10dc27a84010d8a2712005c0092482002420180ab001500fe58d81671999000e01f800300122f8402d802504fe300202dc40321322ffc56b849b18060a6c7828bea80af043458c403f8806002405581571d56002e60080250041000e201800901220e8c0058002804330046018617178d000e1d1849b08be000c004840301560244601827b15ae2f1c08882650041002e78580ab0aae02ca004c01b13e900160028009081e002c002c4830b7a103c15082b3000a1ccc80e402380460024005c00b1da9008e0bb807901310086086844b1139006e201900715ae00fc59d8021003600cc02b84130046103c24980c3029a3dbc76087110e1e05d43af87391a62298c86a8bd705ea0bf47fc80b10d4218dc1c380d1088a0c9c0268dec807f008408b8033004602fc8ea402197f6006c2098021200e00cc01f87170e16016c56b8bc71cb608145eb813f1675016e010801b0a1200fc38b848722c6008c8038ad717c2157428091fb017500fe00d84130042008c8038ad7040a0292010c05b00ce30dc010916b18f900860338057007e006c0108509200e2c6c01191fb0a1a47d464d8b73199239041e1406788061f0c01185bd007e006c0338df308ae149c7748df90fea1a640978bd704824202033c023081e019c0bb81331c75019e5f0801b007e100c3e1843500ce04bc0a58df909ca2f5c222845116762fac35483ab1ab609342918b8b067e14746d640678f86016c01f8023081e38ec0ba8db922d62d1a02dc023081e0994600823b0f9100fe201802300fe1f0c049803f197e48ac618403f804600fc2838c36807f008c01f8617183100fe01185bd029a103c00d8077072e00fc7df87110e121c343af8cff0e7a0c943b9805b08f6015c71d8e331b2a40a469b81750276099c86a8a6305ea2f5c6ac80670d46020a049c07f22d62f82041c32906560e040d186fb00d61d140e7828680ff401c56b8081012202b400d841300fe013c1e883b5012641740198023010602fe3848cff014b0f0c59d4093803600cc011840f0bda030c24984190a3a172c0788693108a04b4097817513b101fe01185ed014a013c93585410036104c05f807f073603c42498033108a172c097868d0106340404940f1851a172a05fc0330046184c3cc40a5814a) (ReplayFast.packedGroup 6 0x20440b082591402095c1a788230b82024c00d82b482c301f43328d1f105614bc6f984b31aed05760588051007e034c8fe806b07220d1c0b4834b0be6057c0ae898103ca2792076c00907a216fc6a98ffe80a30024069805107a24892028c07d001202c4786803f01a647f4035841700e6057c0ae80a5071a01444f2825913010146058807d02be02941c980ed11ca45240288323252a07940df8521209e151c7bd894313b60502052c36b06de029452c415f81620b0c16383928233009c29580b108ce2ffc84b842681bf3f345ff40d381a6037a078d075015503b632085c92471034e004806b082e143c03e8dd280d70024005801901a6142406f806b07ae42649358d4b009e0444479816d15ae03b478680b104b22794086887481db002452a9011091e208a035c009014e034c005806b009e10b41da406b8162037c850850911e605b45ff8119045601ac6fd40df885a0ec2069c0b1001647f406f8323200a38ac115811101a605b44798bff15ae04140b08873118a0aec45f40d380fa02c40058df91dd220740b5835306a227945ff8ad7020a222448b80d31239037e03e8ddb0012029c03e80b10012002c8fe815f075e01ac22d84532142006420b80df01e20e444728ceb02d214bc076816302ce02c40b2902b0441058e118816281db02c4078839101da05a668f85c10696178a076c0b101e22394675839101be002c0af806b01da059e827834300260962076c0b1001201f420b800b23fa057c1d7806b08b614bc078839101be114c85084450032058c07681652056485a0b2c91f12461b8c490416381620f644f240f180fa002400591fd02be01ac22d90a1082e03c41188d1f0a5e01ca078c0df23fa057c1e8844501e202c45ff8a1513fe14141c4816481e302c4019800b01da058c0a68f6d0e1e34c40b38505071218ac07888eb07ee2dca0b3c0330906163437384a682c7002c82e816282cb085c49a4163810e1c341928bff1b6e3252076c0b10066002c15780870e1e34c461880b100fa002c2828f15201e163423d923b1699037e004807d0162002c8fe815f075e01ac22d84532142105c07680df07ea07e4297822d05ce01ca076c0b1001247f42af84ef250a08ac0af83d10032105c076864701b244bc0fd92270036058c04f8601073d058e00485d1014501ae088803f11e605b40358ad682c302c45ff822b0231057e058807d23fa002c6a58dfb076a0ec4115804f2142376c5ff88f30325033e067907f06c9056e8518dd482af25f44bd86d112f1048e03e84bd024634bc3234151816209620a5c009004a0fa48dd4005801201f420b8509090e00120a0c2b119622082062c0c522c102962e380a4827f13fc5d2413b8626002209bc2c51dc5041e004849303160dd4083827c825b04b44e086d5137904b636786e1137d01ce039821a81af31a40a58a1e81670cd422340ab92862ffa054c009085a044405488f302da01ac58a89d7156e2b9c0198483071214143d380f10d3218c42c08b1880d7002421680a9021a21ec282887b142a30c403580ab0dda21dc83b887e810709644f288ba807722bc45686d3114900d600580b10076020c0048493031604b421d8034810700240c591cd0076361c2bd837080d70a4414990af010d015e004849301b2062c21084f101320dd4633403b8012018c05991cc806b002401a80b100164894279803b01ae015c30f8c3080af02c40a68f6f0e1e34c402b91e908ce12a4374924e80af3dbc3878739029a09148e8403b95fa31dc01d8c18806b283450a8f1113ad002e03e80090162207c201803500ae062c24982750842036404c8101025a0bf453190e30106044400581370c063394216806a8107119c315802680d7228437488aa80af01f4004849300ae4734216860319c9015e004806320c202ca01ac00903161084051801d21c6100c053805f002243d46c38083103e002c01a817305fa341c35c81a51ff236241dd80e8806b002421090f50316028c00e90e3001604bc20180a700aa007c008881f0162124c53182f9067a0d040888edd00ae3d14279813b13ca41140eb914b041204fc4e8852b006a01ac381873922a227fa09fc0331ce2119c11d802682770024201818b08423d1421690f501460074871800b0821015e004818b0842124c87a82f91dba100c051801d21c60d0419e80d90b8e002c0538061003e00446c3881f0162015c672842d0c0e161482289e5082104e644c86e91125015e004818b0842028c02f8d8708ee18fc24990f505f23b7400e90e306720cf45318403001604bc0538055003e0044041881f01621354912805707ae41144f281110276119c01384631a4609b202bc1110cea0bcc10480570272009c00086ff0e061c2c39c813f1ede32fa09fca2123a2281209cc1390c5627fa09ccedf159d015e0888139022204ec233862700ad04ee44b8883034e224a09cc02721f632fa041c07d0012124c0c584210a12410c4068f450f52180c2e390f5010602b209bc3411b8104d6358858080fb01f400440dd81ba066c0d481ab035a2212098c3cb0afa151a095c095105e0e3208fc4c1220a131a08dc3d7009e0eca083c12d003a432a07ec4bd060503de350823901dd03ce0c58ce51a0e128a078c39102e223aa077c505029a15bc25240e3902234aa06cc07d082e0ffa068c5c106ed)))) (q (q (ReplayFast.packedGroup 6 0x8a616182c10245089e05f82b8833f067c24b422387de0c32110c1630b29085e2f0838e828742cc701407f80fe06c2056c5090159008e1f88022812f025c0a140a5858e029203cc14d00f107f60b181fc840f11b403a4107820e35f20e4c4b10a49071e0b18a5882ff0104953417382c62eda0b7c1630c1104e60b186048263000c27640678006019a08dc0931f51045610b80ba809700c402583ce821b11740038c7e817b071c10381450261026e28789c4804301d40b7809b0a6a0082058c3f91d123a6a041ce75027501d609c80070179009e1ea817e802b05cc0b8804d022900360cd84ea800f02ec003863117fd001e00a80070a9a426423f80070a4e02fc00a8027130e043411a800d07ca05341eb805d085e13cc806844502362b5a006c0bf002a001c2a685510a4e017403a8987021a300456b8617001a046c2298c0308f637440934075a1322e2a006c027017e005411a80070a4e083c67b800d130e04340198f6d0e1e34c4384814d00ea1cf456b811b088a173c253407d8162020a03dc07d0391002603d8008843f01f425e40fd80fa03f204cc0990011036606c8008808f011c00440f381e60022048c07d01210096012800881c701f4071404980fa0124004406780fa019a011c07d0045086e8718008842b01f429740cd819a00220ffc07d03fd025e03e8096842702c416a42078162127a06dc0db001107f603e8272828f01f40a341f981621882016c02d001107c688d800881eb03d400441ef84ba00220f6c0b1063d07ae1ad800883d302c442641e780fa14da0f1c07d07190786299800883bb02c481f41d999ca00220e9c0b11ba9073e15e8008839b01f46fe41c78162274a0e1c0b111c9070603e8830837f02c468541bd80fa20a20ddc07d05ad06de03e8824836702c452140f980fa03e20d8c823001106be9168008835b3d1400441a980fa13620d3d1cd0011069603e881c834740f4004419f840e00220cdcef5001106567ff8008832702c478941919c1200220c7d0ff001106363e08008831743d400441899b0e00220c1d0cb0011060603e860282ff40cc004417d80fa20420bdc07d1ce505de0c4800882df02c462540b7816202da0b3c1e10011028e0518008813b0274004406180c2002202fc05f0011058e211800882c302c4502415d816230f20adc0b1186d055e0588c42827302c460c413181622ba2093c07d07fd048e0588278823302c45a6410581622d1a076c0b107150386058839081a702c41c940cb8162095a05ec0b107b5029e058822c814302c4114409f816208aa04dc0b1173900be03e802e8127062c004406b83220022031c18f0011016e04d800880a3027c004404f81420022025c41d001100c60318008804f00c4013803f000e153450d4027800e1534018802723ea32fa013c031000e153484c8bb3000e15340138033002a149c10782351b6a1c4484e870c806318ac00a4019816230c200ac0b1000e153461b8015009600fc00390990a4e00848fe850f00fa00240589099000e149c01f804b002a00842a884170a9a14bc00c80e104b227942338111093a2262010c0b1173a281c61f823f029a091a00ac3d7245e0024058807d009600841eb8da7007e001c2a885412132149c20b8015173a281c6228af1047e3e6470384ff028a0434388870f07fe1efc39c85bb0179005600480b100fa00841eb803f000e15342a885412132149c20b90331c0e151c1ff83b30b76374412c89e5002a00c44ff808508861c4423c87bf058a0b2447285d90cf20e3434c86d88097184c010c0b1000e153461b4007817e001c01083b5009e2b5a010c04b00422ffc028806b07a22faa003c007009600845ff805100d600cc065810d00b60f44000818d1929016e0588111004237ec115888a800f00845ff8df30c3202c4004804b00422ffc028806b1872327458e805b000e2ed2035c0331a26300a028c009016200845ff80a70096041410b8dfb13fe30e409380331e0a3894573877d1be60732010c00907ae0ec40498021096e4892010c07d001202c41eb83b124d6004420b806b014600840539099002a012c0a3809301a61154227811900a203b42f589e48233002405883d70762024c22a844f2132029c12c8e9b237d014603e8009082e12f4028804681db02c436c839105aa49cc09b40d380fa02c48e7813708c23d7c4f2825901a649cc7b3882b0972055a069c455089e01460918050807700ec06988b10dd622a2069c6d10dbe229a049c00907ae00842879224804300249358011082e01ac051804f07ae0ec4025818f0322024c900808f004201442c482c3239e279a014c07d0051024e1eb922e80d7002403e804b082e027c03580932086019c8f84093801201f420b83d700d60ec406980ed012612ac697805081db0f5c1d8804b19d20142069c0b100963c4c076409380120f5c912406ba4d6013c1eb83b12132012c00480b1240201446748fff061e056c2dc40518b6a16c417791ce809702c401f80d323fa012c8ff84b51a860e0c6a69075210e04644f282590271012e028804b001201f420b881101a6018c1e885bf0262053c4cd404b80120574028803f01a647f4035841700fa02c40048811138a07243ac804b071a028c16092851ff2004400f83b702c207a40f3834f04b6024c721416180fa02c40048011076e) (q (ReplayFast.packedGroup 6 0x3a431f8477044e06b487e816d04a903361c480ba818f017406380c9019a03e6108820a81db10b4072c9a50d9e269a066c42d018e039433c867d0cba16d406682030245033606380cc81cb08a4066c42d047e02ea064c1e300ce1b1a063c2eb01a503061478291118102d608290dd15ad02c62e081e70272146c68f406580ca0afa055c005251d025e00292488117001409782d080d30d340704005817618ac0028c0080ab15d40d340378266461c8894025803a004402f91a70226039200bc6310175002600488830342225a004c19d03562432002c0c30176100c02e80170d62001491780370012051c04a802510d619f4114823e804b01540128195002e1ac401b8403245e01740048147012a1f8c0038041026a01a408991cf0cf200ec85a8fd90c7e0b1c28f80c900a60332034c1950806023c02e80170d620b04339822900d2028c00e918501fa0d6425c84af08863a6c06c40698582100c917805d002e1ac40cb812108c21774056403b807619e202ac025032a005c3588037080648bc02e8009028e025416282cb0cfa19e409a803b8142050a012c403245e00dc004805d004a11e477d805f0326028a012c403002e1ac401b922f00ba00240a3809501fe1f8c0038041034e00ec09a857500d2068c0128052807749448eb867c8013100c00b86b103d6421c0044037880648bc00b81c3006e00ec0d881eb012e122423a81948077100c01b830b245e017400b86b1028e04b201bc40302be070c91780170d62178c2f58f0d07f2170c9509215233206542c483fb12a62ffa002c403000e005c358842d006e0694774814b000a498415680b100e500de00b86b1080610b40458bd90176001c02e803b028e015409a8037038633ac02480ab0162152c05a8981046a2e1205ac0b10806001c00b86b10bba0d0c95080d9098e006c05a40b1802e1ac42f185eb07f24a8426140ab802e1ac42d482eb239e43aa01bc095041616bc01b820f027d0156201805d085a00ec0a3801717b2001c358818f0092025469d90a121d501260e181791376028a01dc403000e005c35885c103623e7478681eb210e0d841b3822100e615f49508e070cd2047a012c01707d23f6200bc403002e001c01f803b0a1200940d28049245e3ba427280c707d201540b5818f01b647c40ec403b8156038401d80170cfa0022055c03b007e017400b82c30582078c055842d01620d9c0d880d9232e03b41778d3b12822ffa058c0e106fe07e2055c03b007e005c04780b101562d42058c2c3058a001c0d880d9097e465c6a9804b07bd00ee02a81eb007e005c7d6803b018207e42a5859d1fc619e40d380d9058a11e409583e90161030602a81eb1f5a00ec3f180170a9e40541b385e3046217140bd8209044a08740ed81d5239e234409780f9025602ec04784f303d2038401f805d040a0c0407480c1059a06d4043c08713e906d6388870f0ea21ce414a81b504be0df207cc0f909dd05ee00b854f0bc6170c02a87e303d60aa42da812b009a0fa40ff80e901fe0652095c11103d2038412288a70d9e22a201dc05501c2005c21685a921d6178c1f487cd048a00ea063c0070a123ba427283e924c206b40b540ad85860bbc06885b480130174095809506f60de400486c1031217040d882231e1902ae1b380ca802f100c00b86ab00ba001c04780e101560154119818f036e028c96381a5098902ae00b80e1011e00fc02e86ab0fc6344483a8d8b0b4607ac1608d1d049e09f405d81cd1c0e08a42ef822d015e089c055838504721b6c4bb40ab8176001c62b8b9f1cda313a00bc0ad015612b40d884bb0d56100c02e80d9038203842e185df002e344483a82c305820bbc17e80c7031210b485840ad815612b40d884bb0806017406c81c101c2177c11488d1002d02ae2848402802f396468f8147002e12ec4e2401780aa02b40bb8e591a3e1aac352801701563b1405140178452064c089817b03ca38547438857002e03944c683d882f707dc053417780c23e946f082e1014d02ae02a8d1f0bca396435580a3018e2f5c18488571dde147c8cb80a70155031e0638136815b396468f8147138a015472c809f1f061a9428984bb007e10b47e68bb117ae07b405683091aaa0bfc6e08f1902ee007405140ad9c42081447c88d480ab0154201805d000e023c01f922f03d602b41fc85c302f612dc0e085df097616e41fd915f032a11c441984ef24aa44d40de81a32452039c02941bd81c208940de830917ad06f642b81df01c905ee02a840303d648bc00480ed81c20252056c05d037a4a5c06c4055880610b4070807303d605ec35586a501da00fc12781eb000e01740e68e070bb616cc104825323e20dec83480a3044e001402a80ad1b6204bc37f821922c6081a129c0e10465093e32285c30a7e093c8af417b81c21a9412b40ed8b3e094c201805d07aa05ec0f585890b8a0b0c16380ed04af1b1c11942538ae6170c012859f0c821b142f1840300ba06f407089c4849f44bc065424d84c606c20f8ce6d044d0296052836d03e1092e0be803c84770104113824b047602ea125c15b20a6089a10fc21f008d09266ef85ad1f4903fe07f824785e2044a121c62b0175090630085b0847b169411e423f89f60a241458932847b07ec17780a6846710b44e2422f8246028a116c1c10bbe0792115c0930945) (ReplayFast.packedGroup 6 0x9400688f3085a235202cc0091a22006c01c8233047602ec1c4896e803700e400980090d5a01642ed8e9b00363444033c039002608cc2dc80de803700241fc815f042604c40e7842d1a220344196801a80b3000c0dd80d90632041401880bb00b201961098b8d014501660048d610072004c119819509a2485c49b4039800a004c0048d7d0d0a09f408387f1030647c4018801d002202ec201803f0072191431e86b30b86036402a8319020901560028007069e0d4c12a88f3039203aa01cc0091afa100c01f868500720544027c6ad0bbe06ec3234039801209f41638d7d030600c42c482c1080602ec00187f10026008435689eb0382041486d800880430014003800923de3e8c11d8389123616cc90b40138012004c01a827c8027100c01c82ef0412027c0098021017608cc00486a70d5a023c011804f0c3e327401f8227021a01dc705404f800a08cc00486a70d5a023c011803f000e187c5dc8a23190a39b46524023800a01540ca86f10c8d0086104802304be0084027861f000a18ac66b404f807e187c3158a27177e0e247b7823509090086002803f0042184c0ad4023800a0024266801300720bbc119805d0586082401189c5042a18f42c48195177a0622011c233007e069c066803f044e017400486990476008c093847b01dd00e604f80130012028416582c703ea07ec0fb840300ba00fc01c804f000a008c11d80090412028402e803f03f61a640be8127007a11ec11981a7044e03bc0664023800a008c004404f80121ab402785db1a2208cc4f3404f80ba0c640938645091e020a01cc1510bbe178435386ad024e476473a8647091e04ea009c2e702be0282004c01302be038400482e704260284069803b1c7a062405d82ab041218ac30f8581008208ec01c86070b4a169c0964039995a39ac5134013880602fc02780bb071200e4004820900263dbc38683251c1602ec3158c9a805b00b40b340398072013e02e80090062013c04a805701ea078c032807280af051c0c180c8809f08f46c581a6807302ec1c48013007e001c315861f0c6208ec01c401380ba004c004804f05de15a42f58f0d04a2027c05082c70b5e0324072404f80e610b44d286e1134500ee16382c1014d00b612f823b0529004e2018005002600fc0b889df005a07a447586e711dd00b60f48005085a004c01f89df02e2239a009c005005a143c0094035858e0b04050402d800a004c0048403000e00fc216822b00160dd402b809505de08f477980ff0fc619e40d3863f020211dc10d82cb002a0282009c0050026100c01f80f28027100c07c800900e6004c2d7808e80270bbc6a280a70c760b1c3644009801200d404a8073000a013c28a850f085a13540d480bb013208fa004c05900260024201802d085a04c424783f909d6070c1888477027202da016c009006a04b2004c0590806004c01a800906de01740af80c9011e02f40d4832d0bf6006e2db8bfe80130164070840300ba0dbc06480130012059c00e802d002210b40df81c302be26dc05d803f000e00d4033801b01d204bc1a484451f3a377c11d803b041e089c0c38ba280cf001401f88f302da202a004c01300b2100c02e836f019202f4033842d037e02ec01f8007038600d430085ff037603ec8a3819f0122149c0a8823b0076002410782270be22e8a07dc40301db001c1ef40bd806207f40c44065885a13540ca405980ca004c20180bd02f2062408280130806017405e80e100b205e4051801f003a1b2c01f803504a22d446ef9035065e0d14045814080cb004c20180bd01761b2c0af803502f20624701842d00ca025c14481d0817b00142018059007e001c00980e1006a06c47ce8f0d1fc20d84950833104a2050407d844d01da278c05e40fb9e1a167c09640ed800a100c02c81b11fc200d47ce92a10282038412883311e1a00fc0038013089a278c062c63113b5016602c80ba816f05e40c4407b800a289466a806b829a03ea009c013009e00d4035812c809f013c26e807a80d710b42014013806a004c05b86e700a21bb40358998816f014405b806b132902de02886e100d6264a009c041000a0db401a8065054a084c17482df009e02dc00380d90192171c2e0823b02ca4a840a8880b03c6019c137811b11e6039c67d8013018a3542066c005044e02ec11b8e6b192900d601a8402818f0bac10940b9800a2fea043c0f5054a028a01ac0bb000a00d401f863100b23e7478681b10b8208c4293806d0cee04e41b08067103e09c404887bb176202e4386808680db1704013925080b318ac6004039800a328c6418a2100b23d3c01c8d8f1fce39b473586f90e121c3410686550ef60c943dc901900da0efc2038f8880d70a2405d403b923e1b9c4914035800a00d407e842d018e0b04163850f0cfa01ac01d80310312060c5c680cd01d900d600280c7058203f48e7842d058e0b2401f805d0226143c3f182470cf219f432e81431da63fcc01a8183043e05b4076835903d1044e160805d02f20db40518011003e370a07ec0c7058e03f40bc836f06da062402e80a30022007416082c9239e33ac3f1867901d218fc23b800d012e091445686cf115d041605d803f000e18c430f8bb1191e28947368caa81fb031c160803f00ba03e40a3837b06f2060c8e78189003a004400280bb05820b243f182470cf2))) (q (q (ReplayFast.packedGroup 6 0x460018251000e002c05d805d00121ab402081c101b205dc16d85c30466004400e81d319ce028c4a981750c3e01ea00ec00304a2019c020800903ca01bc743833b06a2022c06040118012000c128800700161ab402e81c105b608cc020803b03ca01bc743833b06a2022c09e400b80ba00246be827d00ae00ec6f082710381001e002800304a2002402281b10b82347c138807103ae143c0f78498800700240018403000e00fc0058011003a06c42e086a70d5a155409c809d004200ac1a78353005e15cc04f8025119a1b74460402f800a04e468680090c8e079c21c8441005e014c073850f1b321b5a015c00500420044001801d0b8204e420180090d5a001c68f80b107a6167404d4021800a000c008801d0b8204e420180090d5a001c1a5816901620f4c2cf8184803b00440018403001600fc0048151047600741a6804f11b2196c36a88d6803b001411d800902c6004e1258066802300140018403001602ec01f800700120044300801323de3e8c0a8823b0712007404f921700fa01a4010401d8c02009c2d89147085a018c71e89708027000c00580bb002217fc004906b00a206c424784d300260c644078353011a344417880dc8027100c00180bb0022002483581b109a6023c02880bd01d9004600280110016100c01f80070006058c004802b0362021c00e805f00c200c47c382c100260d4c01c816c806300142e0816f0d5a06c40038053103e123c4f584df08ca146c2b98f9102d2027c02a402b800a00440058403007e001c001800923de3e8c018802b055600d47c38059011a10b40d485fb0b6101660028341031605b2025c8d30dde235a015c0090022002c015834d0696044411d824510e900c60058403007e002404f921700560d3403e4011817600140048011099a100c00d81530d0a1acc33380311f46002c00181630056082404f80270096056401f80590199012e004808d01ce33cc0ee8061014500c6004834d06de06fc073402b84aa0d4c11d80648023002c201803f000e000c0b18009036217040b7847b010e00c400e801100be018405d804b00d20d4c1a883f707a60e847e88319029e10e427980e90212019400280090d3200ac0d9404b802607248d34013859a02841b782548017100c00380030012004c0d881c9000a000c009800b0012178435685c1067e0d3c201880f007e011c025855502e6014402d88f300fe031405d405b800a04bc01f800913c6039c0ee8d99046616e47e687ba809700140d8812f02c60024043906b0c02207c4f588f322de4762023c005025e00fc00e801100b604942d540138016100c01f815080170014201803f001606cc0a689f48017100c00180130016011c033804b1a3e170403686770271012e002804b0005011e002800b0026100c01f80070006002434286b30362347c023803909ee113483585a1017601960328293107d019648a828b1235011e0028d1f03620024342881f091e0192005c013025e100c01f8003001218ec33286670cb60d54023806700161d62033d1e712ee1bbc4c44047800a04bc0b188f300e6011a009c005025e100c01f800300120d1c00988f300ce013c33280e705d20034039c01d002203aa033c005080600fc00988f300120d1c09780030362347c2e086a7038e06fc073843900cb214405d86310f75013e002804b82c6085400440138806002419a812f000e000c08d80390036004c32d80c70251004e00280090006100c0038335025e046c01c81630026085201ccd1f00fe0f4c27b4013800a100c003800923de0cd4097811b0be6045c0af8347060a1924332801303220b3c17382e9007226244c289671a4e249201cc039009622544b580cf12fd012e06a87530eaa1d8c3e58365112224644b6811505b900e648b896112ca04543b283648027002419a812f023617cc08b83470806000c18280b3003a06bc00681bf059e004c01c888f033a241a01cc039112a0674485403981aa1d4c3b18365121206744484013921e067444d40038806001400180130a1e023a012d2170175004e00980390006025c01280bb041e187c5da4025885a002486f894f20ee1b544a5400d80ba0192001c005002600240018403000e003401291ef0096013c1ea824b0b71016628280090d32089c31583eb09062dca027c00500360b0c00180090b12092c2d9404b800a009400d8403000e00248f78013001a0b0c2c180f100110096201800d0006002435386ad004a070424786470a36013c01880670095013e00480250bc2100c35385db0006070424783070209009600486ad004a19d420180130072003401282eb05ca002435686a7007e08a401180bb00b210b42d181d9009e02bc031c005017600fc0038505192a31dc0f88bac809f0014353800706a6013c12a91d9248e45bc4794059800a02ec20182f105d60b941618007001216d405685890bca491c1c4835301ce227c56b402387aa008c68e40258806004c00682c3004a01642d985e50b720f5406840598806009400486ad001a0b0c031805880cf138411480a280c71794791919708de012a02cc105080500360048d11001a00fc0a880258012203c2f08066803700142818008801b000c006805f05920b2c031822e801b001401f8007000600e4004801b099a01641a6833502be084c5c6811b0312028c11d80ab08ee) (ReplayFast.packedGroup 5 0x35f4285400d800a003400c800501860004264818d001a0024201805d0d7205f435b865b01c2020430f800f0362207c0b888ed011a1b5426988f0801f0014660400d800a132400480010806017435c817d0d6e196c07080c301021a6405d861f0a0a06341f5847b0362036422485df0096019c083817080173dbc0614007800a04bc4ef87af009a3792001c10f11d90006002800b000e000c0e28305001200041a78353001a00f40078013002205741c488df11da18c40cc40118026003c0008231000e004401980890e1e34c439c8009067e0d4c1a7800b060a1a64282807906be43dc254801b071201ac8e888df11c60d8c17b82d28037046408d81568027001400780010462001c0018011006602243878d31001200343598665017218ac78a8de300ea112c05a4011848600140078009000e000420183530082002c0b08a2107121414473842d11d5003e0028007000601040078009001a1acc332801121ba20da008c0110292010400789d08023001402089f7001f00140048007001a1acc3328003029a04cc0a28ad921ba2cf2006c40300ba05f40044001800a001c00180090002199c359823b0d0a0034141800b00cd0006001800d1f4a00240008011001e35f2008c005000e08ec201805d0016004c0044001800a001c11d840300ba002c0048013000a00040038403007e0174001800d1f4a002c00d8009099a1a147d1815303061b1c7d2818303ca004400f82ed003a33cc26981810145007e0f08241014d00060028403007e0174001800d03ca08247d2800b0012001c216817d005200f4119805701ea3e1c008801d02120bb4000819b0e0a1d4405d8389005900764cf801d06aa03740498cee803b001402c816d09260602008c1e51f4a07d40fb8dad01b6016410f8354801f03d47c3400d8806001400380090cc61acc343868901b1002e0028007003600242668003068e0d2c201805d0016038c7d281e51c7a028a005c00508060174004834b068e001c00d84cd0006084c17380e303c9001e002800700120cd41a3834d0006094435380410016156c2a7902f001a058c00781b1049a029410b8441087a01c40df8cfb01520652006c0050012176c83b87f10806017406c81bb042e10e428780970092011c08e400b8012001c1a3800304a208047d2800d0805001e002800304a2002435686a70082001c0e5854f080601742f285c300460a0c1fd842d0466041c02b801f04924a441a88042800f100c003800304a2002402e8011003a002c2b48d651ac2085c1388ddf045204dc051400b800a002423d800b01761a644e284f30c6205fc1f5861f19a9007600182511f06)) (q (ReplayFast.packedGroup 3 0x43e40f940078006002c3878d310186002434c9158800700140068cbb000a00340048001080601740be86b70cb635e4070810b0022003c0018d7d04660fea001c0050806002400086b900ba05f46bc80c30066020468f8231019602143878739000a000420180c30102002402e817d1ad2390c00381c50d6e196c070801709fe06e408480150006237a008c00501760004004840300ba1ae40be8e431ad235e40618033002e020434c8c6901ae13fc01b823902062ddc388870f0ebe1ce4194861f09fa0e940dc82f519aa05d458f810913c6347c00a80ca801f001400680090002100c02e817d0d6e196c070802707aa) (ReplayFast.packedGroup 1 0x103d2001406180810012000435c840300ba03840be8d69001a000c05d800b0e221d7c0038c5f02aa08e481c82f500d603dc0ba847b01b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24912 : (runProg 6 (evenMask 217) (s24912,get4 s24912 0) p24912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h68 h72 h80 h85 h102 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u4 := (R (R (R (R (R Z6811 u21 21) u44 44) u68 68) u85 85) u108 108)
  have u16 := (R (R (R (R (R Z7416 u21 21) u44 44) u80 80) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s24912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z979 91),Z6976,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2850⟩,⟨⟨Z247,Z4919,Z247,Z247⟩,⟨Z1201,(R (R Z7130 u44 44) u108 108),Z1201,Z1201⟩,⟨(R u37 Z2284 37),Z7755,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),Z5191,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z7252,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u64 Z2449 64),Z3353⟩,⟨⟨Z739,Z5491,Z739,Z739⟩,⟨(R u16 Z1618 16),Z7395,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R Z2641 u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1026,Z7024,Z1026,Z1026⟩,⟨(R u101 Z1999 101),Z7650,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u72 Z335 72),(R Z5002 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1244 72),Z7159,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2350 u38 38),Z7783,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u64 Z3174 64)⟩,⟨⟨Z647,Z5324,Z647,Z647⟩,⟨Z1514,Z7280,Z1514,Z1514⟩,(R u121 Z2529 121),Z3403⟩,⟨⟨(R u16 Z781 16),(R Z5710 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7522,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2677,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4572 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R (R Z7055 u21 21) u85 85),Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z7678,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),Z5077,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),(R (R Z7202 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2377 u102 102),(R (R Z7821 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3252⟩,⟨⟨Z680,(R Z5376 u36 36),Z680,Z680⟩,⟨Z1536,(R (R Z7329 u21 21) u85 85),Z1536,Z1536⟩,Z2570,Z3491⟩,⟨⟨(R u65 Z872 65),(R Z5788 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1799,(R (R Z7567 u21 21) u85 85),Z1799,Z1799⟩,(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4700,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z1154,Z1154⟩,⟨(R Z2166 u108 108),(R (R Z7714 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z504,Z5125,Z504,Z504⟩,⟨(R u91 Z1422 91),(R (R Z7225 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2421,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z707,Z5431,Z707,Z707⟩,⟨(R u27 Z1558 27),Z7360,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2589,Z3579⟩,⟨⟨Z925,(R (R Z6925 u44 44) u108 108),Z925,Z925⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2797,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4360,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z6986,Z989,Z989⟩,⟨(R u37 Z1970 37),(R (R Z7621 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2855 u120 120)⟩,⟨⟨(R Z272 u38 38),Z4937,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1208 56),Z7134,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2307 101),Z7760,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z565,Z5210,Z565,Z565⟩,⟨Z1502,(R (R Z7258 u44 44) u108 108),Z1502,Z1502⟩,Z2463,Z3372⟩,⟨⟨Z764,Z5507,Z764,Z764⟩,⟨(R u64 (R u16 Z1626 16) 64),(R (R Z7493 u21 21) u85 85),(R u64 (R u16 Z1626 16) 64),(R u64 (R u16 Z1626 16) 64)⟩,(R Z2646 u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u68 68),Z7037,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u72 Z2044 72),Z7656,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u64 (R u56 Z2873 56) 64)⟩,⟨⟨(R u72 Z389 72),Z5011,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1326,Z7167,Z1326,Z1326⟩,⟨(R Z2355 u38 38),Z7791,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3194⟩,⟨⟨Z668,Z5333,Z668,Z668⟩,⟨Z1524,Z7288,Z1524,Z1524⟩,Z2547,Z3417⟩,⟨⟨(R u16 Z789 16),Z5735,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7533,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2687,Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4588 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1135,(R (R Z7061 u44 44) u108 108),Z1135,Z1135⟩,⟨Z2134,Z7683,Z2134,Z2134⟩,Z2946⟩,⟨⟨(R Z455 u89 89),Z5082,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1388 91),(R (R Z7208 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R (R Z7827 u44 44) u108 108),Z2382,Z2382⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u16 Z684 16),Z5397,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1540,Z7337,Z1540,Z1540⟩,Z2577,Z3512⟩,⟨⟨Z890,Z5854,Z890,Z890⟩,⟨Z1813,(R (R Z7572 u21 21) u85 85),Z1813,Z1813⟩,(R u101 Z2740 101),Z3854⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4724,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1170 u21 21),(R (R Z7104 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2170,Z7719,Z2170,Z2170⟩,(R u121 Z2980 121)⟩,⟨⟨Z509,Z5139,Z509,Z509⟩,⟨(R u91 Z1426 91),Z7232,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2430,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z717,Z5443,Z717,Z717⟩,⟨(R u91 Z1580 91),(R (R Z7370 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2593,Z3603⟩,⟨⟨Z933,(R (R Z6952 u44 44) u108 108),Z933,Z933⟩,⟨(R u37 Z1885 37),(R (R Z7595 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2804 u102 102),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4400,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z1003 4),(R (R Z7002 u44 44) u108 108),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1985 101),(R (R Z7630 u21 21) u85 85),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u56 Z2860 56)⟩,⟨⟨Z300,Z4954,Z300,Z300⟩,⟨(R u56 Z1216 56),(R (R Z7145 u44 44) u108 108),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2316 101),Z7766,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5261,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1506,Z7267,Z1506,Z1506⟩,(R (R Z2485 u80 80) u128 128),Z3378⟩,⟨⟨Z770,Z5535,Z770,Z770⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7498 u21 21) u85 85),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u56 Z2652 56),Z3696⟩⟩,⟨⟨⟨Z35,Z4544,Z35,Z35⟩,⟨Z1095,Z7044,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u64 (R u56 Z2877 56) 64)⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z5056,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1344,(R (R Z7175 u21 21) u85 85),Z1344,Z1344⟩,⟨Z2361,(R (R Z7798 u44 44) u108 108),Z2361,Z2361⟩,Z3204⟩,⟨⟨(R u16 Z672 16),(R Z5353 u36 36),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1528,Z7315,Z1528,Z1528⟩,Z2557,Z3446⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5751,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1759 u102 102),(R (R Z7548 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2694 u120 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4662,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z7085,Z1139,Z1139⟩,⟨Z2150,Z7691,Z2150,Z2150⟩,(R u57 Z2952 57)⟩,⟨⟨Z472,Z5090,Z472,Z472⟩,⟨(R u27 Z1396 27),(R (R Z7217 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,Z7834,Z2409,Z2409⟩,(R u64 Z3267 64)⟩,⟨⟨Z689,Z5403,Z689,Z689⟩,⟨Z1545,Z7347,Z1545,Z1545⟩,Z2581,Z3550⟩,⟨⟨Z901,(R (R Z6904 u21 21) u85 85),Z901,Z901⟩,⟨Z1845,(R (R Z7576 u21 21) u85 85),Z1845,Z1845⟩,Z2758,Z3862⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z4904,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨Z1184,Z7112,Z1184,Z1184⟩,⟨Z2211,Z7736,Z2211,Z2211⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u27 Z518 27),Z5147,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),Z7236,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2434,(R u64 Z3283 64)⟩,⟨⟨(R Z721 u80 80),Z5457,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1590 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2616 u59 59),Z3633⟩,⟨⟨(R u27 Z945 27),(R (R Z6961 u21 21) u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R (R Z7601 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 Z2810 56),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4444,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1011,(R (R Z7018 u44 44) u108 108),Z1011,Z1011⟩,⟨(R u101 Z1995 101),(R (R Z7645 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u64 (R u56 Z2864 56) 64)⟩,⟨⟨(R Z324 u8 8),Z4964,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u72 Z1233 72),(R (R Z7153 u44 44) u108 108),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2325,(R (R Z7778 u44 44) u108 108),Z2325,Z2325⟩,Z3158⟩,⟨⟨Z621,Z5315,Z621,Z621⟩,⟨Z1510,(R (R Z7274 u44 44) u108 108),Z1510,Z1510⟩,(R u57 Z2493 57),Z3385⟩,⟨⟨(R Z774 u80 80),Z5584,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7507,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2662,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4552,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1109,Z7048,Z1109,Z1109⟩,⟨(R u121 Z2096 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z406,Z5066,Z406,Z406⟩,⟨(R Z1356 u89 89),Z7182,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2368,Z7812,Z2368,Z2368⟩,(R Z3208 u128 128)⟩,⟨⟨Z676,Z5371,Z676,Z676⟩,⟨Z1532,(R (R Z7324 u21 21) u85 85),Z1532,Z1532⟩,Z2563,Z3472⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5776 u36 36),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1765,Z7555,Z1765,Z1765⟩,(R Z2699 u120 120),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4672,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1144 u85 85),(R (R Z7096 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2162,Z7703,Z2162,Z2162⟩,(R u57 Z2956 57)⟩,⟨⟨Z481,Z5101,Z481,Z481⟩,⟨(R u27 Z1402 27),(R (R Z7221 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2416,Z7843,Z2416,Z2416⟩,(R u64 Z3271 64)⟩,⟨⟨Z703,Z5416,Z703,Z703⟩,⟨Z1549,(R (R Z7355 u44 44) u108 108),Z1549,Z1549⟩,Z2585,Z3572⟩,⟨⟨Z914,Z6911,Z914,Z914⟩,⟨(R Z1865 u108 108),(R (R Z7584 u21 21) u85 85),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2778 u38 38),Z3881⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4911 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1196 u85 85),Z7124,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7749 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z541 91),Z5176,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,Z7246,Z1476,Z1476⟩,(R u16 Z2439 16),Z3322⟩,⟨⟨(R u16 Z728 16),(R Z5466 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1597 91),Z7388,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2627,Z3641⟩,⟨⟨(R u91 Z970 91),(R (R Z6966 u21 21) u85 85),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1901 101),(R (R Z7610 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2819,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4332 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z6978,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2852⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4922,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,Z7131,Z1202,Z1202⟩,⟨(R u37 Z2285 37),Z7756,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z555 91),Z5192,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7253,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u16 Z2450 16),Z3355⟩,⟨⟨Z742,Z5493,Z742,Z742⟩,⟨(R u16 Z1620 16),(R (R Z7489 u21 21) u85 85),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R Z2642 u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,Z7025,Z1028,Z1028⟩,⟨(R u101 Z2000 101),(R (R Z7653 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u64 (R u56 Z2870 56) 64)⟩,⟨⟨Z352,Z5003,Z352,Z352⟩,⟨(R Z1249 u120 120),Z7160,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2351 u38 38),Z7784,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3178⟩,⟨⟨Z660,Z5325,Z660,Z660⟩,⟨Z1517,Z7283,Z1517,Z1517⟩,(R u121 Z2532 121),Z3412⟩,⟨⟨(R u16 Z783 16),(R Z5714 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1712,(R (R Z7524 u44 44) u108 108),Z1712,Z1712⟩,Z2681,Z3743⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4578 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1132,Z7057,Z1132,Z1132⟩,⟨Z2112,Z7679,Z2112,Z2112⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),(R Z5078 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z7203,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2379 u102 102),(R (R Z7823 u44 44) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3257⟩,⟨⟨Z681,(R Z5377 u36 36),Z681,Z681⟩,⟨Z1537,Z7333,Z1537,Z1537⟩,Z2571,Z3495⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5850,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1801,(R (R Z7568 u21 21) u85 85),Z1801,Z1801⟩,(R u101 Z2732 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4704,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,(R (R Z7101 u21 21) u85 85),Z1156,Z1156⟩,⟨(R Z2167 u108 108),(R (R Z7715 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z506,Z5127,Z506,Z506⟩,⟨(R u91 Z1423 91),Z7228,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2424,(R u64 Z3276 64)⟩,⟨⟨Z714,Z5432,Z714,Z714⟩,⟨(R u27 Z1565 27),(R (R Z7363 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2590,Z3589⟩,⟨⟨Z930,Z6926,Z930,Z930⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z7591 u21 21) u85 85),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R (R Z2800 u102 102) u120 120),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4362,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z992 4),Z6988,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1971 37),(R (R Z7623 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2856 u120 120)⟩,⟨⟨(R u72 Z287 72),(R Z4942 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u56 Z1210 56),Z7135,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2310 101),Z7761,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u16 (R u4 Z570 4) 16),Z5213,(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1503,Z7260,Z1503,Z1503⟩,(R (R Z2482 u108 108) u128 128),Z3373⟩,⟨⟨Z765,Z5508,Z765,Z765⟩,⟨(R Z1653 u80 80),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2647,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u68 68),(R (R Z7040 u21 21) u85 85),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u72 Z2046 72),Z7658,(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨(R u72 Z395 72),(R Z5019 u36 36),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1329 u25 25),Z7168,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2356,Z7792,Z2356,Z2356⟩,Z3201⟩,⟨⟨Z669,Z5341,Z669,Z669⟩,⟨Z1525,Z7290,Z1525,Z1525⟩,Z2551,Z3420⟩,⟨⟨(R u16 Z790 16),Z5736,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1737 u38 38),Z7534,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2688,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4596,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1136,Z7063,Z1136,Z1136⟩,⟨Z2135,Z7685,Z2135,Z2135⟩,(R u57 Z2949 57)⟩,⟨⟨Z459,Z5085,Z459,Z459⟩,⟨(R u91 Z1390 91),Z7210,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2389,(R (R Z7828 u44 44) u108 108),Z2389,Z2389⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u16 Z685 16),Z5400,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1541,Z7339,Z1541,Z1541⟩,Z2578,Z3540⟩,⟨⟨Z894,Z5872,Z894,Z894⟩,⟨Z1814,(R (R Z7573 u21 21) u85 85),Z1814,Z1814⟩,(R Z2748 u85 85),Z3859⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z4726,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨Z1180,(R (R Z7105 u21 21) u85 85),Z1180,Z1180⟩,⟨Z2181,Z7720,Z2181,Z2181⟩,(R u121 Z2981 121)⟩,⟨⟨Z510,Z5141,Z510,Z510⟩,⟨(R u91 Z1427 91),Z7233,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2431,(R u64 Z3280 64)⟩,⟨⟨(R Z718 u80 80),Z5445,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1584 91),Z7371,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2594,Z3613⟩,⟨⟨Z934,Z6953,Z934,Z934⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z1005 4),(R (R Z7009 u44 44) u108 108),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1986 101),Z7633,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R Z321 u8 8),Z4955,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u56 Z1219 56),Z7146,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2317 101),(R (R Z7769 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z5270 u36 36),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1507,Z7268,Z1507,Z1507⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3380⟩,⟨⟨(R Z771 u80 80),Z5569,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z7504,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u56 Z2654 56),Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4546,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1106,Z7045,Z1106,Z1106⟩,⟨(R u57 Z2070 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u56 Z2878 56)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z5057,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1347,Z7178,Z1347,Z1347⟩,⟨Z2362,(R (R Z7800 u44 44) u108 108),Z2362,Z2362⟩,(R Z3205 u128 128)⟩,⟨⟨(R u16 Z673 16),(R Z5363 u36 36),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1529,Z7317,Z1529,Z1529⟩,Z2558,Z3449⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5752,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1760 u102 102),(R (R Z7549 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2695 u120 120),Z3776⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4664,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1140,(R (R Z7088 u44 44) u108 108),Z1140,Z1140⟩,⟨Z2152,Z7693,Z2152,Z2152⟩,(R u57 Z2953 57)⟩,⟨⟨Z475,Z5091,Z475,Z475⟩,⟨(R u27 Z1397 27),(R (R Z7218 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,Z7837,Z2411,Z2411⟩,(R u64 Z3268 64)⟩,⟨⟨Z690,Z5405,Z690,Z690⟩,⟨Z1546,Z7349,Z1546,Z1546⟩,Z2582,Z3563⟩,⟨⟨Z906,Z6905,Z906,Z906⟩,⟨Z1847,(R (R Z7578 u21 21) u85 85),Z1847,Z1847⟩,(R u56 Z2764 56),Z3866⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z4905,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨Z1193,Z7114,Z1193,Z1193⟩,⟨Z2214,Z7739,Z2214,Z2214⟩,Z3093⟩,⟨⟨(R u27 Z522 27),(R Z5151 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1446,(R (R Z7241 u44 44) u108 108),Z1446,Z1446⟩,Z2435,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z723 u80 80),Z5461,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1591 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2621,Z3635⟩,⟨⟨(R u27 Z954 27),(R (R Z6962 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u56 Z2811 56),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4448,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,(R (R Z7019 u44 44) u108 108),Z1016,Z1016⟩,⟨(R u101 Z1996 101),Z7646,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2865 56)⟩,⟨⟨(R u72 Z331 72),Z4965,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1235 72),(R (R Z7154 u44 44) u108 108),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2329,(R (R Z7779 u44 44) u108 108),Z2329,Z2329⟩,(R u64 Z3161 64)⟩,⟨⟨Z639,Z5316,Z639,Z639⟩,⟨Z1511,(R (R Z7275 u44 44) u108 108),Z1511,Z1511⟩,(R u121 Z2516 121),Z3386⟩,⟨⟨(R Z775 u80 80),Z5587,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7509,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 Z2665 56),Z3718⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4556 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z7049,Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z7674,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z411 1),Z5073,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1357 u89 89),Z7183,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2371,(R (R Z7818 u44 44) u108 108),Z2371,Z2371⟩,(R Z3210 u128 128)⟩,⟨⟨Z677,Z5372,Z677,Z677⟩,⟨Z1533,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1533,Z1533⟩,Z2564,Z3475⟩,⟨⟨(R (R Z852 u21 21) u25 25),(R Z5780 u36 36),(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨(R Z1787 u36 36),Z7559,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2700,Z3789⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u85 85),(R (R Z7097 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2163,(R (R Z7705 u44 44) u108 108),Z2163,Z2163⟩,(R u121 Z2973 121)⟩,⟨⟨Z482,Z5104,Z482,Z482⟩,⟨(R u27 Z1403 27),(R (R Z7222 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2417,Z7846,Z2417,Z2417⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z704,Z5417,Z704,Z704⟩,⟨Z1550,Z7357,Z1550,Z1550⟩,Z2586,Z3574⟩,⟨⟨Z921,Z6913,Z921,Z921⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z7586 u21 21) u85 85),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2784,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4914,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1197 u85 85),Z7126,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2276,(R (R Z7750 u44 44) u108 108),Z2276,Z2276⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z544 91),Z5177,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z7249,Z1483,Z1483⟩,(R u64 Z2443 64),Z3341⟩,⟨⟨(R u16 Z729 16),(R Z5471 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1598 91),Z7389,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2630,Z3642⟩,⟨⟨(R u91 Z971 91),(R (R Z6967 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1902 101),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2843,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4344,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z6979,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),(R (R Z7618 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2853 u120 120)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4926,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,Z7132,Z1203,Z1203⟩,⟨(R u37 Z2291 37),Z7757,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z557 91),Z5197,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,Z7254,Z1500,Z1500⟩,(R u64 (R u16 Z2451 16) 64),Z3357⟩,⟨⟨Z744,Z5498,Z744,Z744⟩,⟨(R u64 Z1621 64),(R (R Z7491 u21 21) u85 85),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R Z2644 u123 123),Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4516 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z7032,Z1030,Z1030⟩,⟨Z2011,Z7654,Z2011,Z2011⟩,(R u56 Z2871 56)⟩,⟨⟨(R u72 Z382 72),Z5005,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1307,Z7161,Z1307,Z1307⟩,⟨(R Z2353 u38 38),Z7785,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3192⟩,⟨⟨Z665,Z5326,Z665,Z665⟩,⟨Z1520,Z7284,Z1520,Z1520⟩,Z2537,Z3413⟩,⟨⟨(R u16 Z784 16),(R Z5715 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7526,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2682,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4580 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1133,Z7059,Z1133,Z1133⟩,⟨Z2117,Z7680,Z2117,Z2117⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z441 65),Z5079,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z7205,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2380 u102 102),(R (R Z7824 u44 44) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u16 Z682 16),(R Z5379 u36 36),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1538,Z7334,Z1538,Z1538⟩,Z2573,Z3508⟩,⟨⟨Z883,Z5851,Z883,Z883⟩,⟨Z1811,(R (R Z7570 u21 21) u85 85),Z1811,Z1811⟩,(R u101 Z2734 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z7102 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2168,(R (R Z7716 u44 44) u108 108),Z2168,Z2168⟩,(R u121 Z2978 121)⟩,⟨⟨Z507,Z5136,Z507,Z507⟩,⟨(R u91 Z1424 91),Z7229,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2427,(R u64 Z3277 64)⟩,⟨⟨Z715,Z5440,Z715,Z715⟩,⟨(R u27 Z1566 27),Z7365,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2591,Z3593⟩,⟨⟨Z931,Z6928,Z931,Z931⟩,⟨(R u37 Z1879 37),(R (R Z7593 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R Z2802 u102 102) u120 120),Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4364,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z995 4),(R (R Z6994 u44 44) u108 108),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u37 Z1973 37),(R (R Z7624 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2857 u120 120)⟩,⟨⟨Z290,Z4945,Z290,Z290⟩,⟨Z1212,Z7139,Z1212,Z1212⟩,⟨(R u101 Z2311 101),Z7763,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u16 (R u4 Z576 4) 16),Z5215,(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1504,Z7261,Z1504,Z1504⟩,(R (R Z2483 u80 80) u108 108),Z3375⟩,⟨⟨Z766,(R Z5511 u36 36),Z766,Z766⟩,⟨(R Z1654 u128 128),(R (R Z7495 u21 21) u85 85),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u56 Z2648 56),Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4536,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1040 u68 68),Z7042,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u72 Z2055 72),(R (R Z7660 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R u56 Z2875 56)⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z5040,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨(R Z1330 u25 25),Z7170,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2358,Z7794,Z2358,Z2358⟩,Z3202⟩,⟨⟨Z670,Z5345,Z670,Z670⟩,⟨Z1526,Z7310,Z1526,Z1526⟩,Z2553,Z3441⟩,⟨⟨(R u16 Z793 16),Z5737,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1752,(R (R Z7546 u44 44) u108 108),Z1752,Z1752⟩,Z2689,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1137,Z7064,Z1137,Z1137⟩,⟨(R Z2140 u44 44),Z7688,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z463,Z5087,Z463,Z463⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7212,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2404,(R (R Z7830 u44 44) u108 108),Z2404,Z2404⟩,(R u64 Z3265 64)⟩,⟨⟨(R u16 Z686 16),Z5401,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1542,Z7340,Z1542,Z1542⟩,Z2579,Z3545⟩,⟨⟨Z896,(R (R Z6894 u44 44) u108 108),Z896,Z896⟩,⟨Z1815,(R (R Z7574 u21 21) u85 85),Z1815,Z1815⟩,Z2753,Z3860⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z4728,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨Z1181,Z7109,Z1181,Z1181⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7734 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z2982 121)⟩,⟨⟨Z511,Z5145,Z511,Z511⟩,⟨(R u91 Z1428 91),Z7234,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2432,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R Z719 u80 80),Z5451,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2600,Z3620⟩,⟨⟨Z935,Z6956,Z935,Z935⟩,⟨(R u101 Z1894 101),(R (R Z7599 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2806,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z1006 4),(R (R Z7016 u44 44) u108 108),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u101 Z1987 101),(R (R Z7636 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R Z322 u8 8),Z4957,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1222 u8 8),Z7147,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2320 101),(R (R Z7776 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5313,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1508,(R (R Z7272 u44 44) u108 108),Z1508,Z1508⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3382⟩,⟨⟨(R Z772 u80 80),Z5570,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7505 u44 44) u108 108),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u56 Z2658 56),Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4548,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R (R Z7046 u44 44) u108 108),Z1107,Z1107⟩,⟨(R u57 Z2074 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),Z5058,(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1350,Z7180,Z1350,Z1350⟩,⟨Z2365,Z7803,Z2365,Z2365⟩,(R Z3206 u128 128)⟩,⟨⟨(R u16 Z674 16),Z5366,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1530,(R (R Z7322 u21 21) u85 85),Z1530,Z1530⟩,Z2560,Z3469⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5754 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1761 u102 102),(R (R Z7550 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2696 u120 120),Z3780⟩⟩,⟨⟨⟨Z88,Z4668,Z88,Z88⟩,⟨Z1141,Z7091,Z1141,Z1141⟩,⟨Z2160,Z7695,Z2160,Z2160⟩,(R u57 Z2954 57)⟩,⟨⟨Z478,(R Z5092 u36 36),Z478,Z478⟩,⟨(R u27 Z1398 27),(R (R Z7219 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,Z7838,Z2414,Z2414⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z691,Z5409,Z691,Z691⟩,⟨Z1547,Z7351,Z1547,Z1547⟩,Z2583,Z3564⟩,⟨⟨Z910,Z6906,Z910,Z910⟩,⟨Z1850,(R (R Z7579 u21 21) u85 85),Z1850,Z1850⟩,(R u56 Z2766 56),Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4906,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1194,Z7116,Z1194,Z1194⟩,⟨(R (R Z2219 u108 108) u123 123),Z7743,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u27 Z528 27),(R Z5154 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1447,Z7242,Z1447,Z1447⟩,Z2437,Z3317⟩,⟨⟨Z724,Z5462,Z724,Z724⟩,⟨(R u91 Z1592 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2623,Z3637⟩,⟨⟨(R u91 Z964 91),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1898 101),(R (R Z7606 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 Z2813 56),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z7020 u44 44) u108 108),Z1019,Z1019⟩,⟨(R u101 Z1997 101),Z7647,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨(R u72 Z332 72),Z4970,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u72 Z1239 72),(R (R Z7155 u44 44) u108 108),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2345,(R (R Z7780 u44 44) u108 108),Z2345,Z2345⟩,(R u64 Z3172 64)⟩,⟨⟨Z640,Z5318,Z640,Z640⟩,⟨Z1512,(R (R Z7276 u44 44) u108 108),Z1512,Z1512⟩,(R u121 Z2519 121),Z3388⟩,⟨⟨(R u16 Z778 16),(R Z5598 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7510,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2675,Z3721⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z7050,Z1112,Z1112⟩,⟨(R u121 Z2102 121),Z7675,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z415 1),Z5074,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1358 u89 89),Z7185,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2374,(R (R Z7819 u44 44) u108 108),Z2374,Z2374⟩,Z3211⟩,⟨⟨Z678,(R Z5373 u36 36),Z678,Z678⟩,⟨Z1534,(R (R Z7326 u21 21) u85 85),Z1534,Z1534⟩,Z2567,Z3483⟩,⟨⟨(R u65 Z859 65),(R Z5786 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1788 u36 36),Z7562,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u37 Z2703 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1146 u85 85),(R (R Z7098 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2164 u108 108),(R (R Z7712 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z485,Z5115,Z485,Z485⟩,⟨(R u27 Z1404 27),(R (R Z7223 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z7849,Z2418,Z2418⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z705,Z5420,Z705,Z705⟩,⟨Z1551,Z7358,Z1551,Z1551⟩,Z2587,Z3577⟩,⟨⟨Z922,(R (R Z6919 u21 21) u85 85),Z922,Z922⟩,⟨(R Z1867 u68 68),(R (R Z7588 u21 21) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2786,Z4096⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4915,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1198 u85 85),Z7128,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7751 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u91 Z546 91),Z5180,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7250 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u16 Z2444 16),Z3351⟩,⟨⟨(R u16 Z732 16),(R Z5472 u36 36),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1603,Z7392,Z1603,Z1603⟩,Z2632,Z3644⟩,⟨⟨(R u91 Z973 91),(R (R Z6969 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2845,Z4312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4348,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z6980,Z985,Z985⟩,⟨(R u37 Z1969 37),(R (R Z7619 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2854 u120 120)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4930,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,Z7133,Z1206,Z1206⟩,⟨(R u101 Z2304 101),Z7759,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z558 91),Z5209,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,Z7255,Z1501,Z1501⟩,(R u64 (R u16 Z2455 16) 64),Z3359⟩,⟨⟨Z761,Z5506,Z761,Z761⟩,⟨(R u64 (R u16 Z1622 16) 64),(R (R Z7492 u21 21) u85 85),(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,(R Z2645 u123 123),Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4526,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1033,Z7034,Z1033,Z1033⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7655,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u56 Z2872 56)⟩,⟨⟨(R u72 Z383 72),Z5010,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1324,Z7163,Z1324,Z1324⟩,⟨(R Z2354 u38 38),Z7787,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3193⟩,⟨⟨Z666,(R Z5330 u36 36),Z666,Z666⟩,⟨Z1523,Z7287,Z1523,Z1523⟩,Z2541,Z3415⟩,⟨⟨(R u16 Z787 16),(R Z5716 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7532 u44 44) u108 108),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2683,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4584 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1134,Z7060,Z1134,Z1134⟩,⟨Z2122,Z7682,Z2122,Z2122⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u65 Z450 65),Z5081,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z7206,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2381 u102 102),(R (R Z7825 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u16 Z683 16),(R Z5380 u36 36),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1539,(R (R Z7336 u44 44) u108 108),Z1539,Z1539⟩,Z2574,Z3509⟩,⟨⟨Z887,Z5852,Z887,Z887⟩,⟨Z1812,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1812,Z1812⟩,(R u101 Z2738 101),Z3839⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R Z7103 u21 21) u85 85),Z1167,Z1167⟩,⟨(R Z2169 u108 108),Z7718,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z508,(R Z5138 u36 36),Z508,Z508⟩,⟨(R u91 Z1425 91),(R (R Z7231 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2429,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z716,Z5442,Z716,Z716⟩,⟨(R u27 Z1570 27),Z7366,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2592,Z3598⟩,⟨⟨Z932,Z6947,Z932,Z932⟩,⟨(R u37 Z1881 37),(R (R Z7594 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R (R Z2803 u102 102) u120 120),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4384 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z1001 4),Z6999,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1974 37),(R (R Z7627 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2858⟩,⟨⟨(R Z298 u102 102),Z4953,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u56 Z1214 56),Z7140,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2313 101),Z7764,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u16 (R u4 Z582 4) 16),Z5221,(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1505,(R (R Z7265 u44 44) u108 108),Z1505,Z1505⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3376⟩,⟨⟨Z768,(R Z5532 u36 36),Z768,Z768⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7497 u21 21) u85 85),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2651,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4542,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1041 u68 68),Z7043,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z2058 u102 102) u120 120),Z7663,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R u64 (R u56 Z2876 56) 64)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z5041,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R Z1331 u25 25),Z7174,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2359,(R (R Z7797 u44 44) u108 108),Z2359,Z2359⟩,Z3203⟩,⟨⟨Z671,Z5352,Z671,Z671⟩,⟨Z1527,(R (R Z7313 u44 44) u108 108),Z1527,Z1527⟩,Z2554,Z3443⟩,⟨⟨(R u16 Z796 16),Z5750,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1753,(R (R Z7547 u44 44) u108 108),Z1753,Z1753⟩,Z2693,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z7082 u21 21) u85 85),Z1138,Z1138⟩,⟨Z2148,(R (R Z7690 u44 44) u108 108),Z2148,Z2148⟩,(R u57 Z2951 57)⟩,⟨⟨Z471,Z5089,Z471,Z471⟩,⟨Z1394,(R (R Z7215 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2406,Z7833,Z2406,Z2406⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R u16 Z687 16),Z5402,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1544,(R (R Z7346 u44 44) u108 108),Z1544,Z1544⟩,Z2580,Z3546⟩,⟨⟨Z898,Z6899,Z898,Z898⟩,⟨Z1817,(R (R Z7575 u21 21) u85 85),Z1817,Z1817⟩,(R u56 Z2755 56),Z3861⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z4732,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨Z1183,(R (R Z7111 u44 44) u108 108),Z1183,Z1183⟩,⟨Z2207,Z7735,Z2207,Z2207⟩,Z3052⟩,⟨⟨(R u27 Z515 27),Z5146,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1429 91),Z7235,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2433,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z720 u80 80),(R Z5454 u36 36),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2606,Z3632⟩,⟨⟨(R u27 Z941 27),(R (R Z6959 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R (R Z7600 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 Z2808 56),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4432 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z1008 4),(R (R Z7017 u44 44) u108 108),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1988 101),Z7643,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u56 Z2863 56)⟩,⟨⟨(R Z323 u8 8),Z4959,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1230 72),(R (R Z7152 u44 44) u108 108),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u101 Z2322 101),(R (R Z7777 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155⟩,⟨⟨Z618,Z5314,Z618,Z618⟩,⟨Z1509,(R (R Z7273 u44 44) u108 108),Z1509,Z1509⟩,(R u57 Z2490 57),Z3384⟩,⟨⟨(R Z773 u80 80),Z5571,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7506,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 Z2660 56),Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4550,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,Z7047,Z1108,Z1108⟩,⟨(R u121 Z2093 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),Z5062,(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨(R Z1355 u89 89),(R (R Z7181 u44 44) u108 108),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2367,Z7804,Z2367,Z2367⟩,(R Z3207 u128 128)⟩,⟨⟨(R u16 Z675 16),Z5370,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1531,(R (R Z7323 u21 21) u85 85),Z1531,Z1531⟩,Z2561,Z3470⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5774 u36 36),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1763 u102 102),Z7554,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2698 u120 120),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4670,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1142 u85 85),Z7092,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2161,(R (R Z7698 u44 44) u108 108),Z2161,Z2161⟩,(R u57 Z2955 57)⟩,⟨⟨Z480,Z5099,Z480,Z480⟩,⟨(R u27 Z1399 27),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,Z7840,Z2415,Z2415⟩,(R u64 Z3270 64)⟩,⟨⟨Z702,Z5415,Z702,Z702⟩,⟨Z1548,Z7354,Z1548,Z1548⟩,Z2584,Z3568⟩,⟨⟨Z913,(R (R Z6910 u44 44) u108 108),Z913,Z913⟩,⟨Z1856,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1856,Z1856⟩,(R u56 Z2768 56),Z3875⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4910,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1195 u85 85),Z7122,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7748 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u27 Z531 27),Z5175,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u25 25),Z7244,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u64 Z2438 64),Z3319⟩,⟨⟨(R u16 Z726 16),Z5463,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1596 91),Z7384,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2626,Z3639⟩,⟨⟨(R u91 Z967 91),(R (R Z6965 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1899 101),(R (R Z7607 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 Z2815 56),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4468,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,Z7023,Z1022,Z1022⟩,⟨(R u101 Z1998 101),Z7648,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨(R u72 Z334 72),Z4980,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1241 72),(R (R Z7156 u44 44) u108 108),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2348,Z7782,Z2348,Z2348⟩,(R u64 Z3173 64)⟩,⟨⟨Z642,Z5320,Z642,Z642⟩,⟨Z1513,Z7279,Z1513,Z1513⟩,(R u121 Z2525 121),Z3390⟩,⟨⟨(R u16 Z780 16),Z5599,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7515 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2676,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4568 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z7051,Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z7676,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z429 u25 25),Z5075,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7186,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2376 u102 102),(R (R Z7820 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3251⟩,⟨⟨Z679,(R Z5375 u36 36),Z679,Z679⟩,⟨Z1535,(R (R Z7328 u21 21) u85 85),Z1535,Z1535⟩,Z2568,Z3489⟩,⟨⟨(R u65 Z866 65),(R Z5787 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1789 u36 36),Z7564,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u37 Z2708 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4692,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z7099 u21 21) u85 85),Z1148,Z1148⟩,⟨(R Z2165 u108 108),(R (R Z7713 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z492,Z5116,Z492,Z492⟩,⟨(R u91 Z1421 91),(R (R Z7224 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2420,(R u64 Z3274 64)⟩,⟨⟨Z706,Z5424,Z706,Z706⟩,⟨Z1552,Z7359,Z1552,Z1552⟩,Z2588,Z3578⟩,⟨⟨Z923,Z6921,Z923,Z923⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7589 u21 21) u85 85),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2788,Z4116⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4918,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1200 u85 85),Z7129,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2281 37),(R (R Z7752 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z5190,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z7251,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u64 (R u16 Z2445 16) 64),Z3352⟩,⟨⟨(R u16 Z733 16),Z5475,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1606,Z7393,Z1606,Z1606⟩,Z2639,Z3645⟩,⟨⟨(R u91 Z977 91),(R (R Z6975 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2847,Z4320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24912 ok24912)
