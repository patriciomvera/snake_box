import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s23320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517937393688) (lf 57349) (lf 57349)) (node (lf 7181131823) (lf 9298167915131978907694) (lf 7181131823) (lf 7181131823)) (lf 14295916693) (lf 991351)) (node (node (lf 110512261243017) (lf 900827140340645946) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 13154803780) (lf 3825639465) (lf 3825639465)) (lf 53332555767837) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 1035920282936459304) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 140747018862606) (lf 139100905971869) (lf 139100905971869)) (lf 7852630117) (lf 3326235)) (node (node (lf 999903581552459918) (lf 7084324429206577840156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466157489704943750) (lf 8191237164420267802660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484325) (lf 3318163))) (node (node (node (lf 1597587) (lf 954870333990141982) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 9371846814931498893376) (lf 7449468943) (lf 7449468943)) (lf 12618104422856248573974) (lf 8389615723)) (node (node (lf 9961593105864873598982) (lf 1026930679290298440) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622825) (lf 1112518865231642718) (lf 16711622825) (lf 16711622825)) (lf 1135028616763703452) (lf 14167680482238421467232)) (node (node (lf 10404369013426366930962) (lf 900825488254632000) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953575599) (lf 8117306064141126238228) (lf 12953575599) (lf 12953575599)) (lf 9003074083391570215076) (lf 3391797)) (node (node (lf 1297089473536032792) (lf 8412679153700431380508) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 745551) (lf 122058944790596) (lf 745551) (lf 745551)) (lf 17114718415) (lf 3424627))) (node (node (node (lf 11074183301) (lf 1116999921246863400) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 9371972920119112007752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101239449) (lf 70926889361469)) (node (node (lf 14161240211) (lf 1117010368419266646) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 108860778528776) (lf 35738222026781) (lf 35738222026781)) (lf 140202699612319) (lf 17248821441)) (node (node (lf 33537051025429) (lf 1135030261064368224) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231151800) (lf 8191345242015231868948) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8121016393) (lf 3227973)) (node (node (lf 99517413531813) (lf 6641611585233067819048) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449862223) (lf 130857722298476) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 3441023))) (node (node (node (lf 13355901063) (lf 1008901980485607470) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 12013699092) (lf 1564857) (lf 1564857)) (lf 6241869851) (lf 139104664395965)) (node (node (lf 6641530511650192507012) (lf 1144050657881211000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 95509714830349899516968988) (lf 8191020979543525720078) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1843423) (lf 3244303)) (node (node (lf 990895282651873428) (lf 7895918118056491204636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940559313576148996) (lf 8191237158922709663770) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16846266603) (lf 3391829)) (node (node (lf 11342766215) (lf 9150368781461153497132) (lf 11342766215) (lf 11342766215)) (lf 1843345) (lf 8389566565) (lf 123158389719136)))) (node (node (node (node (lf 286739) (lf 878304192388087836) (lf 286739) (lf 286739)) (node (lf 1342130966965354530) (lf 9150620984139798331438) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16443482325) (lf 2040055)) (node (node (lf 7379454317793297612932) (lf 1116999922454822970) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 16577511494) (lf 4362543129) (lf 4362543129)) (lf 12839492374438441861148) (lf 9408965512754617893054)) (node (node (lf 10330428896601853558792) (lf 864786795630952494) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9298023808194401697948) (lf 8707745986390446866446) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 59930162274341) (lf 3326241)) (node (node (lf 6509813789) (lf 8486313007608072929308) (lf 6509813789) (lf 6509813789)) (node (lf 4899528713) (lf 8707854084876131860516) (lf 4899528713) (lf 4899528713)) (lf 1135037413930598572) (lf 3309929))) (node (node (node (lf 2483101701) (lf 1026927928028200990) (lf 2483101701) (lf 2483101701)) (node (lf 130853629116558) (lf 9298167925027583557696) (lf 130853629116558) (lf 130853629116558)) (lf 9076798001593970114710) (lf 16980599019)) (node (node (lf 927837190414786694) (lf 1144024264971190339) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228341787) (lf 7305577260705321746440) (lf 4228341787) (lf 4228341787)) (lf 53332690001951) (lf 141304359002337)) (node (node (lf 102814874558611) (lf 1116998270368809024) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325087) (lf 108861583835156) (lf 12819325087) (lf 12819325087)) (lf 7449927751) (lf 3359031)) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 876635) (lf 120959567364166) (lf 876635) (lf 876635)) (lf 17248936173) (lf 3408249))) (node (node (node (lf 1006706695) (lf 878304193461829676) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 9298194964217533874272) (lf 103915996881045) (lf 103915996881045)) (lf 16711950537) (lf 114852675792889672121417788)) (node (node (lf 46732801155093) (lf 1035951072684589152) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 130851011411976) (lf 68723570860085) (lf 68723570860085)) (lf 9371954918371161194654) (lf 3293443)) (node (node (lf 6241361941) (lf 1135033559599251558) (lf 6241361941) (lf 6241361941)) (node (lf 565315) (lf 8117306067439661121562) (lf 565315) (lf 565315)) (lf 8120999977) (lf 3162439)) (node (node (lf 6641602578041397330052) (lf 7084387486198430908456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1827023) (lf 9445615774628938547260) (lf 1827023) (lf 1827023)) (lf 2023603) (lf 107212585435160))) (node (node (node (lf 40134926082057) (lf 1116999921649516590) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564851) (lf 1112496870032703508) (lf 1564851) (lf 1564851)) (lf 16846135515) (lf 9445872513900345000124)) (node (node (lf 7822230220957683957892) (lf 1008892088102420508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916399665325) (lf 7231817309306648477710) (lf 103916399665325) (lf 103916399665325)) (lf 17248821469) (lf 3178773)) (node (node (lf 2080563215) (lf 9371657643955939688476) (lf 2080563215) (lf 2080563215)) (node (lf 1026930679425286276) (lf 8707863086577828479002) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941613) (lf 3424599)) (node (node (lf 15503581351) (lf 9297969755648862617644) (lf 15503581351) (lf 15503581351)) (lf 14698586323) (lf 7852564533) (lf 138551552508028)))) (node (node (node (node (lf 1106053) (lf 1008913529384468508) (lf 1106053) (lf 1106053)) (node (lf 7315365933) (lf 9298023803242437673012) (lf 7315365933) (lf 7315365933)) (lf 16443416725) (lf 2039929)) (node (node (lf 10470162564) (lf 1026927930309902400) (lf 10470162564) (lf 10470162564)) (node (lf 12953526453) (lf 15839158380) (lf 12953526453) (lf 12953526453)) (lf 139103053766813) (lf 70927023841345)) (node (node (lf 12416393365) (lf 837768496401563700) (lf 12416393365) (lf 12416393365)) (node (lf 4362592287) (lf 84672327663636) (lf 4362592287) (lf 4362592287)) (lf 134706081079493) (lf 3326245)) (node (node (lf 4362313753) (lf 9298023790048298139676) (lf 4362313753) (lf 4362313753)) (node (lf 110514274869385) (lf 108864268189756) (lf 110514274869385) (lf 110514274869385)) (lf 13503584176538450182222) (lf 3260781))) (node (node (node (lf 4630814725) (lf 878296496611885096) (lf 4630814725) (lf 4630814725)) (node (lf 483379) (lf 9372081002112122585152) (lf 483379) (lf 483379)) (lf 14430150809) (lf 17114816731)) (node (node (lf 1187983) (lf 1026937276360065108) (lf 1187983) (lf 1187983)) (node (lf 855787295844221082) (lf 84671522357256) (lf 855787295844221082) (lf 855787295844221082)) (lf 105784551419033653416149022) (lf 17249067201)) (node (node (lf 981871590655615122) (lf 1035937875122503752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325151) (lf 130851816718356) (lf 17114325151) (lf 17114325151)) (lf 1108016365720846534) (lf 3359035)) (node (node (lf 55528894308389) (lf 9298185919634883772444) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925327) (lf 140750776959046) (lf 1925327) (lf 1925327)) (lf 17181819116) (lf 3187075))) (node (node (node (lf 4764852231) (lf 1026927928967725100) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 9150621013826612281444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1117015867253227720) (lf 139105067180253)) (node (node (lf 83418980840616371454885892) (lf 1035953271707844708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 8191246156226359771144) (lf 35738221977629) (lf 35738221977629)) (lf 1843297) (lf 3178761)) (node (node (lf 103914386186389) (lf 6198808653873847435288) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 108861986488346) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 9150485872852442087464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040714439) (lf 8707863122861712195676) (lf 16040714439) (lf 16040714439)) (lf 1859795) (lf 107213927612460))) (node (node (node (lf 79791760605869319544422404) (lf 954870335466537012) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1564823) (lf 12013830180) (lf 1564823) (lf 1564823)) (lf 14967070875) (lf 2089087)) (node (node (lf 5838725143) (lf 963857191340261406) (lf 5838725143) (lf 5838725143)) (node (lf 139100906021021) (lf 8707601871202370748430) (lf 139100906021021) (lf 139100906021021)) (lf 7181475939) (lf 3293461)) (node (node (lf 105014032031887) (lf 7895963154052764991516) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687899719) (lf 120957285662756) (lf 56630687899719) (lf 56630687899719)) (lf 1639378441399517284) (lf 3244381)) (node (node (lf 2751782921) (lf 9371846803936382615596) (lf 2751782921) (lf 2751782921)) (lf 64327672045637) (lf 16712114389) (lf 878307490654584856)))) (node (node (node (node (lf 1204359) (lf 1144021518205829148) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 9371846811632964010042) (lf 15906218149) (lf 15906218149)) (lf 1761367) (lf 17249018041)) (node (node (lf 1171471) (lf 1144021520621748288) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 17181335680) (lf 12953526441) (lf 12953526441)) (lf 139103053717661) (lf 70926889590881)) (node (node (lf 32437673631771) (lf 864793392700719162) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 8707556838504631844884) (lf 4228243487) (lf 4228243487)) (lf 1099008066820260036) (lf 3260715)) (node (node (lf 1297089471254331416) (lf 9371846795140289593372) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1646789) (lf 130854501072956) (lf 1646789) (lf 1646789)) (lf 17114718443) (lf 3285391))) (node (node (node (lf 13221568645) (lf 954870334661230632) (lf 13221568645) (lf 13221568645)) (node (lf 1466515) (lf 9371954905720602493000) (lf 1466515) (lf 1466515)) (lf 14430052505) (lf 9372081034554964132026)) (node (node (lf 1812111379) (lf 1144030866671910996) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078618) (lf 90169080578056) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123710025162911) (lf 17249050849)) (node (node (lf 1286173) (lf 1144031962760986710) (lf 1286173) (lf 1286173)) (node (lf 8657575993) (lf 7305793440084505690132) (lf 8657575993) (lf 8657575993)) (lf 9076870067985174806694) (lf 3440961)) (node (node (lf 88255274414894044227608580) (lf 9371846796239801221150) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 128657491869890) (lf 140752253354076) (lf 128657491869890) (lf 128657491869890)) (lf 2023669) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1144021519279570988) (lf 13355786375) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 9127780360) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1117015867253129368) (lf 141304224653533)) (node (node (lf 117108525703317) (lf 1117019164512288870) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311901) (lf 9445795890026731372552) (lf 68723839311901) (lf 68723839311901)) (lf 8657838173) (lf 3293449)) (node (node (lf 12684861589) (lf 8264898033328603856920) (lf 12684861589) (lf 12684861589)) (node (lf 1613893) (lf 130852219371546) (lf 1613893) (lf 1613893)) (lf 909419) (lf 3244363)) (node (node (lf 6912548903) (lf 9150611973642008690728) (lf 6912548903) (lf 6912548903)) (lf 16040714383) (lf 8389599349) (lf 107215269789760))) (node (node (node (lf 110512261111943) (lf 1116999922052169780) (lf 110512261111943) (lf 110512261111943)) (node (lf 2023575) (lf 12617932860) (lf 2023575) (lf 2023575)) (lf 1810525) (lf 115457138711704186634747998)) (node (node (lf 14429642899) (lf 900812294115098664) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472877) (lf 120955809267726) (lf 139101174472877) (lf 139101174472877)) (lf 15504007331) (lf 3195163)) (node (node (lf 122608365592719) (lf 9150341751067296202780) (lf 122608365592719) (lf 122608365592719)) (node (lf 127008023044231) (lf 140748495257636) (lf 127008023044231) (lf 127008023044231)) (lf 1639378441399468076) (lf 3162463)) (node (node (lf 92919873962120) (lf 9150485876150976970798) (lf 92919873962120) (lf 92919873962120)) (lf 12544308434414017740820) (lf 16980549813) (lf 1026927927625547800))))) (node (node (node (node (node (lf 155655) (lf 711654507528044572) (lf 155655) (lf 155655)) (node (lf 1342104577880981538) (lf 9371954891426951331886) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 121510330785989) (lf 1040503)) (node (node (lf 6198790635083801870468) (lf 954870335869190202) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639449) (lf 13154312260) (lf 3825639449) (lf 3825639449)) (lf 68725718556701) (lf 9445881521099734106302)) (node (node (lf 1677910025) (lf 1116985076229275688) (lf 1677910025) (lf 1677910025)) (node (lf 139100905906333) (lf 7231970431693979353102) (lf 139100905906333) (lf 139100905906333)) (lf 7315693637) (lf 3178785)) (node (node (lf 999903581552427150) (lf 8264925057125391384604) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1646665) (lf 8707745998485074772004) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 3342687))) (node (node (node (lf 1597603) (lf 963877533244899358) (lf 1597603) (lf 1597603)) (node (lf 131403384938639) (lf 8412724209487914467392) (lf 131403384938639) (lf 131403384938639)) (lf 14967038163) (lf 8389615675)) (node (node (lf 96217938927759) (lf 1035937878545055816) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 78074452492296) (lf 16711622809) (lf 16711622809)) (lf 1135030266232471708) (lf 14167680482238421270592)) (node (node (lf 87421711769747) (lf 1008911879311720512) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 8707601874500905631764) (lf 12953575583) (lf 12953575583)) (lf 1099008066820014244) (lf 3424565)) (node (node (lf 1335331) (lf 9150548916650155622428) (lf 1335331) (lf 1335331)) (node (lf 876623) (lf 129755526299716) (lf 876623) (lf 876623)) (lf 17114718383) (lf 3539315))) (node (node (node (lf 13221666949) (lf 1135014319756378152) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 9150620998433449492552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16711852233) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 120955406614536) (lf 68723839311931) (lf 68723839311931)) (lf 140202699579551) (lf 9482770506747171569856)) (node (node (lf 51129237069845) (lf 1144037460319125600) (lf 51129237069845) (lf 51129237069845)) (node (lf 140750441922748) (lf 9445723839029763080212) (lf 140750441922748) (lf 140750441922748)) (lf 8121016361) (lf 3260741)) (node (node (lf 125905692598437) (lf 8412499016312405999656) (lf 125905692598437) (lf 125905692598437)) (node (lf 6375989263) (lf 140753327095916) (lf 6375989263) (lf 6375989263)) (lf 2056439) (lf 3506559))) (node (node (node (lf 13356032135) (lf 1008913530592428078) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 16577101844) (lf 1515687) (lf 1515687)) (lf 6376087579) (lf 139104127525053)) (node (node (lf 7822122132367603810436) (lf 1144052856904466556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115557187765) (lf 8707529813608332689422) (lf 106115557187765) (lf 106115557187765)) (lf 17248821471) (lf 3260687)) (node (node (lf 1302559) (lf 8264852999531353325596) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 8117459189826991996954) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943843) (lf 3490133)) (node (node (lf 15503532199) (lf 6862999537914772619308) (lf 15503532199) (lf 15503532199)) (lf 123159128375440) (lf 8389566549) (lf 125357412974692)))) (node (node (node (node (lf 548883) (lf 878307490923020316) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (lf 14832803989) (lf 2089207)) (node (node (lf 7379454317793767399558) (lf 900827140743299136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120705081) (lf 14765416540) (lf 8120705081) (lf 8120705081)) (lf 12839492372788973043740) (lf 2105473)) (node (node (lf 10268893333) (lf 1008901983707070510) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808193998979228) (lf 8191246159524894654478) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 130307497681093) (lf 3178789)) (node (node (lf 4362330137) (lf 7084387479601361141788) (lf 4362330137) (lf 4362330137)) (node (lf 4899512329) (lf 8707863092075386617892) (lf 4899512329) (lf 4899512329)) (lf 1957999) (lf 3178861))) (node (node (node (lf 4630585349) (lf 1035935127282958366) (lf 4630585349) (lf 4630585349)) (node (lf 130854635823246) (lf 9371954901322555981888) (lf 130854635823246) (lf 130854635823246)) (lf 15101255893) (lf 16980599003)) (node (node (lf 927837191354318991) (lf 1144024269602144328) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8254873627) (lf 8117233999950018412552) (lf 8254873627) (lf 8254873627)) (lf 69825498701855) (lf 141304359002305)) (node (node (lf 120407060603027) (lf 1135012668878323776) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325179) (lf 120956211920916) (lf 17114325179) (lf 17114325179)) (lf 6912794663) (lf 3408183)) (node (node (lf 1351717) (lf 9298167905236374257692) (lf 1351717) (lf 1351717)) (node (lf 1486246157188972610) (lf 122059079008326) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1958125) (lf 3424633))) (node (node (node (lf 4764803079) (lf 878307491996762156) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460773) (lf 9298276029010826690656) (lf 134702859460773) (lf 134702859460773)) (lf 15101141145) (lf 114852565098911132447113276)) (node (node (lf 46732801187861) (lf 1117015865977405536) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 140746616209416) (lf 33539064438813) (lf 33539064438813)) (lf 9371954918371161129118) (lf 3318163)) (node (node (lf 6241624093) (lf 1135043455203901560) (lf 6241624093) (lf 6241624093)) (node (lf 581699) (lf 8707601877799440515098) (lf 581699) (lf 581699)) (lf 6778593321) (lf 3211591)) (node (node (lf 8412526040113757855906) (lf 8486340035802906968104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1958095) (lf 8707854102468317904964) (lf 1958095) (lf 1958095)) (lf 2056419) (lf 107212853870620))) (node (node (node (lf 9740061028098481635332) (lf 878304193998700596) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466535) (lf 12013748250) (lf 1466535) (lf 1466535)) (lf 14832853147) (lf 9445872513899808129212)) (node (node (lf 7822230220957885309060) (lf 756691608480841758) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139100906021045) (lf 8191048001141289992206) (lf 139100906021045) (lf 139100906021045)) (lf 17248821469) (lf 3195157)) (node (node (lf 6375596047) (lf 7084306414808068325404) (lf 6375596047) (lf 6375596047)) (node (lf 8412670170696942895236) (lf 103365099356196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 59930565189677) (lf 3490135)) (node (node (lf 15503515783) (lf 7084387488397454164012) (lf 15503515783) (lf 15503515783)) (lf 8043744303020015894674) (lf 7852433461) (lf 139651064135806)))) (node (node (node (node (lf 1204357) (lf 1026927927893983260) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 9371846808334429126708) (lf 59927477723173) (lf 59927477723173)) (lf 134705007206597) (lf 13872528070710259515448)) (node (node (lf 11543904388) (lf 1035935129564659776) (lf 11543904388) (lf 11543904388)) (node (lf 12416622761) (lf 15973376110) (lf 12416622761) (lf 12416622761)) (lf 139103322218709) (lf 70927023808609)) (node (node (lf 12416393353) (lf 864790094165835828) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 6936669407425293664276) (lf 8523358271) (lf 8523358271)) (lf 134706081079461) (lf 3162411)) (node (node (lf 6509797401) (lf 8412616103305648078876) (lf 6509797401) (lf 6509797401)) (node (lf 1646791) (lf 120958896275516) (lf 1646791) (lf 1646791)) (lf 13503516619794991923246) (lf 3309933))) (node (node (node (lf 1122437) (lf 878300894658461736) (lf 1122437) (lf 1122437)) (node (lf 1482931) (lf 9371900862525073948744) (lf 1482931) (lf 1482931)) (lf 16711950551) (lf 17114816699)) (node (node (lf 9731956873) (lf 1035944475614822484) (lf 9731956873) (lf 9731956873)) (node (lf 1126004373065261234) (lf 6936669400828223897608) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 105785658228184424664121374) (lf 141304358772929)) (node (node (lf 981886983952629915) (lf 1117002668415320136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581121) (lf 140747421515796) (lf 1581121) (lf 1581121)) (lf 1108016365720846502) (lf 3440955)) (node (node (lf 55528894341157) (lf 9150620974244193681436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794243) (lf 122060555403356) (lf 1794243) (lf 1794243)) (lf 1007733) (lf 3219847))) (node (node (node (lf 9597689991) (lf 1035935128222482476) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 9372081032898448162936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008923978503880856) (lf 139105067180221)) (node (node (lf 83418980840616371656237060) (lf 1117018065000661092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311925) (lf 8781541966586139164680) (lf 68723839311925) (lf 68723839311925)) (lf 70925010329693) (lf 3211529)) (node (node (lf 12684861595) (lf 7084252369413516525592) (lf 12684861595) (lf 12684861595)) (node (lf 1630403) (lf 120956614574106) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3342663)) (node (node (lf 8412526040113757855876) (lf 9371846801737359360040) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13893165199) (lf 1859763) (lf 107214061830190))) (node (node (node (lf 84122371432583) (lf 1008913530995081268) (lf 84122371432583) (lf 84122371432583)) (node (lf 2023615) (lf 1112496871106445348) (lf 2023615) (lf 2023615)) (lf 14698569883) (lf 70927023824991)) (node (node (lf 10671562903) (lf 1008893187614048286) (lf 10671562903) (lf 10671562903)) (node (lf 106115557138605) (lf 103363622961166) (lf 106115557138605) (lf 106115557138605)) (lf 15504023779) (lf 3375385)) (node (node (lf 122606218076303) (lf 8264898035527627112476) (lf 122606218076303) (lf 122606218076303)) (node (lf 98530627489893313900199942) (lf 122056797306916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1639370194860933164) (lf 3277149)) (node (node (lf 2751766537) (lf 9298167914032467279916) (lf 2751766537) (lf 2751766537)) (lf 51132995510293) (lf 16712114357) (lf 900827138058944536)))) (node (node (node (node (lf 1335431) (lf 878300893987373086) (lf 1335431) (lf 1335431)) (node (lf 15906349229) (lf 9298167921729048674362) (lf 15906349229) (lf 15906349229)) (lf 52232641372183) (lf 1153058410315284664)) (node (node (lf 1216014782356905990) (lf 954873085252239432) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953526425) (lf 17180917879) (lf 12953526425) (lf 12953526425)) (lf 1135030266232520916) (lf 70926889590849)) (node (node (lf 10404224882845128286226) (lf 1008908580776837178) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523341871) (lf 9445426601454356086804) (lf 8523341871) (lf 8523341871)) (lf 1099008066820260004) (lf 3309867)) (node (node (lf 10625756967207314882584) (lf 8412670146501176623132) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 13490495625) (lf 140750105870396) (lf 13490495625) (lf 13490495625)) (lf 16040943791) (lf 3309935))) (node (node (node (lf 1220741) (lf 1008913530189774888) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 8486529204579442917448) (lf 1482805) (lf 1482805)) (lf 16711868569) (lf 2072701)) (node (node (lf 5570256915) (lf 1008923977362178134) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 8707601867903835865096) (lf 1548349) (lf 1548349)) (lf 140202833862815) (lf 17249050817)) (node (node (lf 1946378261) (lf 1026943870007279712) (lf 1946378261) (lf 1946378261)) (node (lf 11806492703664705601592) (lf 8117450179329202356244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8121016421) (lf 3522881)) (node (node (lf 95119098552483) (lf 8412724190796216795166) (lf 95119098552483) (lf 95119098552483)) (node (lf 6375989319) (lf 129757271130206) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 3359103))) (node (node (node (lf 10134610055) (lf 878300895061114926) (lf 10134610055) (lf 10134610055)) (node (lf 466967) (lf 1112492471180820488) (lf 466967) (lf 466967)) (lf 1117015867118911640) (lf 141304224522429)) (node (node (lf 99516071190661) (lf 1135033563021803622) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661785629) (lf 81373390077966) (lf 33538661785629) (lf 33538661785629)) (lf 1585337444088922204) (lf 3326217)) (node (node (lf 14832345237) (lf 8265006119719660945432) (lf 14832345237) (lf 14832345237)) (node (lf 55531042054213) (lf 140747824168986) (lf 55531042054213) (lf 55531042054213)) (lf 876643) (lf 3260747)) (node (node (lf 6912598055) (lf 9150620980841263448104) (lf 6912598055) (lf 6912598055)) (lf 1695889) (lf 8121131109) (lf 109964250185800))) (node (node (node (lf 92919001391241) (lf 1135014320561684532) (lf 92919001391241) (lf 92919001391241)) (node (lf 9076653869361316282518) (lf 12617441340) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725987057755) (lf 115457138711704186634747966)) (node (node (lf 10671546503) (lf 954855489643642920) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472861) (lf 122055320911886) (lf 139101174472861) (lf 139101174472861)) (lf 8634112179769926238370) (lf 3244315)) (node (node (lf 855771350710796430) (lf 9297915703657241051164) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466157489772093634) (lf 7231970443788607258660) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906726117) (lf 3211615)) (node (node (lf 101166412513416) (lf 9371846805035894243374) (lf 101166412513416) (lf 101166412513416)) (lf 12544308438262509764628) (lf 16443547861) (lf 1035935126880305176))))) (node (node (node (node (node (lf 286727) (lf 878288799225069596) (lf 286727) (lf 286727)) (node (lf 1342130966160048162) (lf 8486529190285791756334) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 117112149942421) (lf 974951)) (node (node (lf 7379382255801213173892) (lf 1008913531397734458) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120639541) (lf 16577495108) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441861204) (lf 9445881521099733975230)) (node (node (lf 1677893641) (lf 1134999474738790440) (lf 1677893641) (lf 1677893641)) (node (lf 7084401006900703232156) (lf 7305757407988951777294) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7315693605) (lf 3211553)) (node (node (lf 2080612377) (lf 6862999529118679597084) (lf 2080612377) (lf 2080612377)) (node (lf 4899528773) (lf 9445615761434799013924) (lf 4899528773) (lf 4899528773)) (lf 16980484269) (lf 3440993))) (node (node (node (lf 873787397950718084) (lf 1008893184392585246) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 104465350049934) (lf 8486511185782886891584) (lf 104465350049934) (lf 104465350049934)) (lf 14430134471) (lf 8523833403)) (node (node (lf 96217938911367) (lf 1117002671837872200) (lf 96217938911367) (lf 96217938911367)) (node (lf 9150449853405299277976) (lf 81372987424776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1826911) (lf 141304359002361)) (node (node (lf 102815008792731) (lf 1026926277821235264) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341567) (lf 103364025614356) (lf 17114341567) (lf 17114341567)) (lf 1892455) (lf 3506485)) (node (node (lf 303139) (lf 9371909845535072895004) (lf 303139) (lf 303139)) (node (lf 745539) (lf 130855037943876) (lf 745539) (lf 745539)) (lf 140203773485287) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1144021519011135528) (lf 13221798021) (lf 13221798021)) (node (lf 93091568007182266614972436) (lf 9371981927318366765128) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14295834777) (lf 68726792364093)) (node (node (lf 1220629) (lf 1144031966183538774) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 122054918258696) (lf 33539064504365) (lf 33539064504365)) (lf 9371954918371161194702) (lf 3195139)) (node (node (lf 51131384569883) (lf 1135032460087623780) (lf 51131384569883) (lf 51131384569883)) (node (lf 140750441922744) (lf 90170288537626) (lf 140750441922744) (lf 140750441922744)) (lf 6912811049) (lf 3293509)) (node (node (lf 125906229469349) (lf 8486285992607378423848) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731087) (lf 140753461313646) (lf 7449731087) (lf 7449731087)) (lf 2023651) (lf 3178881))) (node (node (node (lf 7305658333200028598407) (lf 1026927929101942830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1515671) (lf 1112492471986126868) (lf 1515671) (lf 1515671)) (lf 14967087323) (lf 9445872513900345131228)) (node (node (lf 7822230220957885309074) (lf 756688309945958424) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115557187757) (lf 9445399576558056931342) (lf 106115557187757) (lf 106115557187757)) (lf 17248821471) (lf 3293455)) (node (node (lf 2080595983) (lf 8412426952121298173980) (lf 2080595983) (lf 2080595983)) (node (lf 1026937276696404162) (lf 8191345245313766752282) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16846282987) (lf 3359063)) (node (node (lf 11745419427) (lf 7084360466799689891884) (lf 11745419427) (lf 11745419427)) (lf 5839167571) (lf 8389566517) (lf 126456924602470)))) (node (node (node (node (lf 548899) (lf 900827138327379996) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 9297996781644673400884) (lf 4094009381) (lf 4094009381)) (lf 16443416773) (lf 2023655)) (node (node (lf 7379454317793767399556) (lf 954870336271843392) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120639529) (lf 16577691740) (lf 8120639529) (lf 8120639529)) (lf 12839492374438441811996) (lf 70927023841401)) (node (node (lf 10268893321) (lf 1116988374764159022) (lf 10268893321) (lf 10268893321)) (node (lf 4362592315) (lf 8707863079980758712334) (lf 4362592315) (lf 4362592315)) (lf 130307497681061) (lf 3195173)) (node (node (lf 6509813785) (lf 9297996768450533867548) (lf 6509813785) (lf 6509813785)) (node (lf 13490512069) (lf 9445795905419894161444) (lf 13490512069) (lf 13490512069)) (lf 69826438324327) (lf 3195245))) (node (node (node (lf 2483200005) (lf 1116999920575774750) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664227982) (lf 9298276011418640646208) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14430150857) (lf 16980598971)) (node (node (lf 927837191354310790) (lf 963886881576763476) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 94905178124558541550665754) (lf 8707529810309797806088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 52232909938719) (lf 17249067257)) (node (node (lf 120409073885339) (lf 1144019868133081152) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 122055723565076) (lf 12819226783) (lf 12819226783)) (lf 131407143526599) (lf 3424567)) (node (node (lf 29140078370853) (lf 9371954881531346681884) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695939) (lf 129755660517446) (lf 1695939) (lf 1695939)) (lf 2105583) (lf 3449251))) (node (node (node (lf 1543626759) (lf 900827139401121836) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460757) (lf 9372063005305799114848) (lf 134702859460757) (lf 134702859460757)) (lf 16711950489) (lf 114852675792886373586534460)) (node (node (lf 83417800140907063963435012) (lf 1135030264486920288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860077) (lf 8117414143935113560072) (lf 68723570860077) (lf 68723570860077)) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 51131384569877) (lf 1144050654458658936) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 103364428267546) (lf 680003) (lf 680003)) (lf 8120770601) (lf 3227975)) (node (node (lf 8412490009117514285188) (lf 8412616109902717845544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695887) (lf 9445795923012080205892) (lf 1695887) (lf 1695887)) (lf 2056403) (lf 107212988088350))) (node (node (node (lf 9740205143286557491204) (lf 878307492533633076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466519) (lf 16577151002) (lf 1466519) (lf 1466519)) (lf 14967070931) (lf 9335178535360133824700)) (node (node (lf 2080579607) (lf 864777999537930270) (lf 2080579607) (lf 2080579607)) (node (lf 103916399599773) (lf 90169483231246) (lf 103916399599773) (lf 103916399599773)) (lf 2105569) (lf 3227925)) (node (node (lf 52228882915343) (lf 7379454319987958022172) (lf 52228882915343) (lf 52228882915343)) (node (lf 1026937276495052932) (lf 107763145932836) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68726792478765) (lf 3178845)) (node (node (lf 8486285992611741450374) (lf 9297996777246626889772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1744981) (lf 16980582645) (lf 878287699444989976)))) (node (node (node (node (lf 1335429) (lf 1116999920441557020) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 7379562422871689527354) (lf 12684992677) (lf 12684992677)) (lf 121510330671253) (lf 17249018101)) (node (node (lf 11544002704) (lf 1116999922857476160) (lf 11544002704) (lf 11544002704)) (node (lf 12416622745) (lf 16577839214) (lf 12416622745) (lf 12416622745)) (lf 123709890928797) (lf 70927023808577)) (node (node (lf 828746454143238280) (lf 1035926880006225972) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228341791) (lf 7231817312605183361044) (lf 4228341791) (lf 4228341791)) (lf 130307497435301) (lf 3195179)) (node (node (lf 6510092317) (lf 8486403079600620503068) (lf 6510092317) (lf 6510092317)) (node (lf 13490512009) (lf 122058407919676) (lf 13490512009) (lf 13490512009)) (lf 13503584176538449985582) (lf 3342701))) (node (node (node (lf 10000343173) (lf 878307491728326696) (lf 10000343173) (lf 10000343173)) (node (lf 1532083) (lf 9371909869724328706120) (lf 1532083) (lf 1532083)) (lf 15101255833) (lf 16846250171)) (node (node (lf 1187977) (lf 1117009268907638868) (lf 1187977) (lf 1187977)) (node (lf 9224227824150620029082) (lf 8117261021547782684680) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 105785658228184424395685918) (lf 17249050873)) (node (node (lf 981886983818403986) (lf 1144024266179592264) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362575929) (lf 7231970434992514236436) (lf 4362575929) (lf 4362575929)) (lf 1108012517094375590) (lf 3326269)) (node (node (lf 88255274378863047984037892) (lf 9298275991627431346204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925315) (lf 129757136912476) (lf 1925315) (lf 1925315)) (lf 1007699) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1116999921515298860) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 9127223304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1117015867253227672) (lf 139105067049149)) (node (node (lf 99516071190675) (lf 1135032463510175844) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738221912093) (lf 8191345235418162102280) (lf 35738221912093) (lf 35738221912093)) (lf 6510338141) (lf 3227913)) (node (node (lf 14832345243) (lf 8264843990133075312664) (lf 14832345243) (lf 14832345243)) (node (lf 1728707) (lf 122056126218266) (lf 1728707) (lf 1728707)) (lf 8255283307) (lf 3162443)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (lf 16040845519) (lf 9224480056518695862450) (lf 107214464483380))) (node (node (node (lf 92918464454791) (lf 1026927929504596020) (lf 92918464454791) (lf 92918464454791)) (node (lf 1368215) (lf 1062947929356861476) (lf 1368215) (lf 1368215)) (lf 16846119067) (lf 70927023726687)) (node (node (lf 14429659287) (lf 1144001176435408926) (lf 14429659287) (lf 14429659287)) (node (lf 106115557138589) (lf 107761669537806) (lf 106115557138589) (lf 106115557138589)) (lf 15772459235) (lf 3408153)) (node (node (lf 122608365592731) (lf 8412471988117571960860) (lf 122608365592731) (lf 122608365592731)) (node (lf 98531217785703672605851654) (lf 129753378816036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1639378441399517228) (lf 3293533)) (node (node (lf 3825541129) (lf 8412616113201252728878) (lf 3825541129) (lf 3825541129)) (lf 12544308438262509879364) (lf 16980549861) (lf 954870333587488792)))) (node (node (node (node (lf 1597575) (lf 878307491057238046) (lf 1597575) (lf 1597575)) (node (lf 129754989961380) (lf 8265042170506912530496) (lf 129754989961380) (lf 129754989961380)) (lf 12618104422856248672278) (lf 2056315)) (node (node (lf 1216014783430647814) (lf 963880284506996808) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16711688377) (lf 17181892736) (lf 16711688377) (lf 16711688377)) (lf 1008927827197329564) (lf 70926889394241)) (node (node (lf 10404368998033204142098) (lf 1116994971833925690) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341855) (lf 90169885884436) (lf 8523341855) (lf 8523341855)) (lf 1062975421309026468) (lf 3326251)) (node (node (lf 1297089473536049180) (lf 9150539909450900865052) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 13490495625) (lf 108864805060676) (lf 13490495625) (lf 13490495625)) (lf 17114718439) (lf 3342703))) (node (node (node (lf 1351813) (lf 1026927928699289640) (lf 1351813) (lf 1351813)) (node (lf 33538930286613) (lf 9150611991234194735176) (lf 33538930286613) (lf 33538930286613)) (lf 15101239497) (lf 70926889492573)) (node (node (lf 10403094675) (lf 1026938375871692886) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026805) (lf 103363220307976) (lf 35738222026805) (lf 35738222026805)) (lf 140202699612375) (lf 17249018081)) (node (node (lf 4093878299) (lf 1035951069262037088) (lf 4093878299) (lf 4093878299)) (node (lf 106115624304824) (lf 8707745989688981749780) (lf 106115624304824) (lf 106115624304824)) (lf 6913040457) (lf 3178821)) (node (node (lf 99517413499043) (lf 9371954882630858309662) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731143) (lf 130856782774366) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 3383707))) (node (node (node (lf 11208351879) (lf 900827139535339566) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123072213014) (lf 12013649934) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1794139) (lf 139104664527069)) (node (node (lf 117110136316053) (lf 1144040762276560998) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570810925) (lf 6936642382528994508814) (lf 68723570810925) (lf 68723570810925)) (lf 15101321437) (lf 3162383)) (node (node (lf 121508719730837) (lf 9371846792941266337816) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910847266882) (lf 7231970438291049119770) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16040960235) (lf 3293515)) (node (node (lf 11342766243) (lf 7379481350381815316524) (lf 11342766243) (lf 11342766243)) (lf 1843401) (lf 8121131093) (lf 116561319952468))) (node (node (node (lf 110511187435657) (lf 1144021519816441908) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 16577429564) (lf 1515577) (lf 1515577)) (lf 68725718605909) (lf 115457138711704186634616894)) (node (node (lf 14429708439) (lf 1008898685172187176) (lf 14429708439) (lf 14429708439)) (node (lf 103915996946589) (lf 129751902421006) (lf 103915996946589) (lf 103915996946589)) (lf 1876069) (lf 3277083)) (node (node (lf 999886538786652302) (lf 6641602571436743295004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7896134315035445444742) (lf 7305757420083579682852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980484331) (lf 3277151)) (node (node (lf 101166412497032) (lf 8486511175887282241582) (lf 101166412497032) (lf 101166412497032)) (lf 14832804051) (lf 16443547829) (lf 1116999920173121560))))) (node (node (node (node (node (lf 548871) (lf 878300893853155356) (lf 548871) (lf 548871)) (node (lf 1342130966965370924) (lf 9150611976940543574062) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14832804037) (lf 974935)) (node (node (lf 7379454313395251101828) (lf 1026927929907249210) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362543145) (lf 13289021510) (lf 4362543145) (lf 4362543145)) (lf 12839366271999406669852) (lf 9445881518900173848766)) (node (node (lf 3825410057) (lf 1144006673993547816) (lf 3825410057) (lf 3825410057)) (node (lf 9298023808194401697964) (lf 8191237152325639897102) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 6778560549) (lf 3277089)) (node (node (lf 4362330141) (lf 7084360458003596869660) (lf 4362330141) (lf 4362330141)) (node (lf 40136939708425) (lf 8707755005684329529380) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590573) (lf 3514795))) (node (node (node (lf 1409359877) (lf 1008913529518686238) (lf 1409359877) (lf 1409359877)) (node (lf 130854635823270) (lf 9150593972437638709312) (lf 130854635823270) (lf 130854635823270)) (lf 14967038151) (lf 17114833147)) (node (node (lf 927828394321764486) (lf 1135017070347386952) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094124059) (lf 7231790284410349322248) (lf 4094124059) (lf 4094124059)) (lf 69825498701911) (lf 17249067261)) (node (node (lf 120407194837147) (lf 1035933477075992640) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 107762072190996) (lf 12819325103) (lf 12819325103)) (lf 6913024071) (lf 3522869)) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 876611) (lf 140750642741316) (lf 876611) (lf 876611)) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 1105927) (lf 878300894926897196) (lf 1105927) (lf 1105927)) (node (lf 101716973625493) (lf 9372081006510169096264) (lf 101716973625493) (lf 101716973625493)) (lf 16711852185) (lf 114852675792889672658288700)) (node (node (lf 29139004497941) (lf 1026943873429831776) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 129751499767816) (lf 33539064504349) (lf 33539064504349)) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 4093878293) (lf 1117019161089736806) (lf 4093878293) (lf 4093878293)) (node (lf 140750441906360) (lf 7231862351899992031258) (lf 140750441906360) (lf 140750441906360)) (lf 8121000009) (lf 3342661)) (node (node (lf 125906229502117) (lf 7084360464600666636328) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695943) (lf 8117450201319434911804) (lf 1695943) (lf 1695943)) (lf 2023635) (lf 3211649))) (node (node (node (lf 1122313) (lf 1035935128356700206) (lf 1122313) (lf 1122313)) (node (lf 2023609) (lf 882803943187972116) (lf 2023609) (lf 2023609)) (lf 14832853203) (lf 9445872513900345131196)) (node (node (lf 7822230218758660702340) (lf 864774701003046936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115557187741) (lf 84671925010446) (lf 106115557187741) (lf 106115557187741)) (lf 1843421) (lf 3326223)) (node (node (lf 6375596059) (lf 9150296715071022415900) (lf 6375596059) (lf 6375596059)) (node (lf 954873085387358340) (lf 9445723842328297963546) (lf 954873085387358340) (lf 954873085387358340)) (lf 1126030764565946594) (lf 3408215)) (node (node (lf 15503515811) (lf 8486313016404165951532) (lf 15503515811) (lf 15503515811)) (lf 14430150867) (lf 7852564565) (lf 136352529252472)))) (node (node (node (node (lf 9518817198302440767492) (lf 954870333855924252) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315234853) (lf 8486367063997741006900) (lf 7315234853) (lf 7315234853)) (lf 14295802005) (lf 2023639)) (node (node (lf 11611119761) (lf 1008913531800387648) (lf 11611119761) (lf 11611119761)) (node (lf 8120639513) (lf 16577708126) (lf 8120639513) (lf 8120639513)) (lf 123709890978005) (lf 70927023841377)) (node (node (lf 10268876937) (lf 1144009972528431150) (lf 10268876937) (lf 10268876937)) (node (lf 4362592303) (lf 9445732842930482954254) (lf 4362592303) (lf 4362592303)) (lf 125909316706469) (lf 3309861)) (node (node (lf 6510092319) (lf 8265006121918684200988) (lf 6510092319) (lf 6510092319)) (node (lf 13490512069) (lf 107764756545596) (lf 13490512069) (lf 13490512069)) (lf 69826438291503) (lf 3244397))) (node (node (node (lf 4630683653) (lf 1144021518340046878) (lf 4630683653) (lf 4630683653)) (node (lf 434227) (lf 9372062987713613070400) (lf 434227) (lf 434227)) (lf 16711868629) (lf 17114816747)) (node (node (lf 9731956873) (lf 1008922877850550356) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393243) (lf 9445399573259522048008) (lf 138001394393243) (lf 138001394393243)) (lf 69825364418591) (lf 17249067233)) (node (node (lf 837756402579759250) (lf 1026930675867746376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325167) (lf 129752305074196) (lf 17114325167) (lf 17114325167)) (lf 127008828350631) (lf 3506487)) (node (node (lf 55528357437477) (lf 9150611967044938924060) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794255) (lf 130855172161606) (lf 1794255) (lf 1794255)) (lf 2105581) (lf 3539321))) (node (node (node (lf 2617368583) (lf 1008913530458210348) (lf 2617368583) (lf 2617368583)) (node (lf 134702322458773) (lf 9372081019704308629600) (lf 134702322458773) (lf 134702322458773)) (lf 16711753881) (lf 141304224768221)) (node (node (lf 83418980732527781374738436) (lf 1144037463741677664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221977645) (lf 8117459179931387346952) (lf 35738221977645) (lf 35738221977645)) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 10537361557) (lf 1144052853481914492) (lf 10537361557) (lf 10537361557)) (node (lf 811075) (lf 107762474844186) (lf 811075) (lf 811075)) (lf 1621351947657871400) (lf 3260743)) (node (node (lf 8412526037914533249156) (lf 8486403086197690269736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966972615) (lf 9445795924111591833670) (lf 14966972615) (lf 14966972615)) (lf 2056371) (lf 107213659177000))) (node (node (node (lf 9740205152082650513412) (lf 900827139937992756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564839) (lf 882803943590625306) (lf 1564839) (lf 1564839)) (lf 16846151899) (lf 9445872510601273245884)) (node (node (lf 5838675991) (lf 900806796556959774) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021037) (lf 7231862345302922264590) (lf 139100906021037) (lf 139100906021037)) (lf 6913040483) (lf 3277077)) (node (node (lf 87421577519247) (lf 7822176177757792567324) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 108862657576996) (lf 1630279) (lf 1630279)) (lf 68726792429613) (lf 3195229)) (node (node (lf 1384489) (lf 9298023798844391161900) (lf 1384489) (lf 1384489)) (lf 51132995625029) (lf 16712114405) (lf 878294296514854936)))) (node (node (node (node (lf 1597573) (lf 1135014318951071772) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 9298023806540972556346) (lf 130304812884133) (lf 130304812884133)) (lf 9003002017000365523092) (lf 16712114361)) (node (node (lf 11544002692) (lf 1135014321366990912) (lf 11544002692) (lf 11544002692)) (node (lf 16711622837) (lf 17180917811) (lf 16711622837) (lf 16711622837)) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 1269787) (lf 1135006071808557108) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8191048004439824875540) (lf 8523341883) (lf 8523341883)) (lf 134705543946405) (lf 3244331)) (node (node (lf 6510092313) (lf 9150485866255372320796) (lf 6510092313) (lf 6510092313)) (node (lf 13490512009) (lf 129754989428796) (lf 13490512009) (lf 13490512009)) (lf 16040943847) (lf 3211631))) (node (node (node (lf 11074084997) (lf 900827139132686376) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 9298167929425630068808) (lf 1466531) (lf 1466531)) (lf 16711868617) (lf 16846119099)) (node (node (lf 1204243) (lf 1135023667417153620) (lf 1204243) (lf 1204243)) (node (lf 1126003273486450842) (lf 8707556831907562078216) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 123710025195679) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 1008923973939626070) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8657575997) (lf 8117414150532183326740) (lf 8657575997) (lf 8657575997)) (lf 1108016365720617126) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 8412471989217083588638) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925339) (lf 130856648556636) (lf 1925339) (lf 1925339)) (lf 111830139851395718072385586) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 9002839869819446395028) (lf 12013600776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1117010369560772760) (lf 141304224719069)) (node (node (lf 99516339658901) (lf 1144039662764933220) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311917) (lf 8707863076682223829000) (lf 68723839311917) (lf 68723839311917)) (lf 8657838175) (lf 3260681)) (node (node (lf 121508719730843) (lf 6346436649659320827928) (lf 121508719730843) (lf 121508719730843)) (node (lf 1859779) (lf 129752707727386) (lf 1859779) (lf 1859779)) (lf 893035) (lf 3195211)) (node (node (lf 3154452519) (lf 8486529186987256873000) (lf 3154452519) (lf 3154452519)) (lf 14966972559) (lf 2007157) (lf 107214867136570))) (node (node (node (lf 110511187370119) (lf 1035935128759353396) (lf 110511187370119) (lf 110511187370119)) (node (lf 2023591) (lf 12616958003) (lf 2023591) (lf 2023591)) (lf 9224371956933029675162) (lf 70927023595583)) (node (node (lf 10671546515) (lf 864783497096069160) (lf 10671546515) (lf 10671546515)) (node (lf 106115557073053) (lf 108861181181966) (lf 106115557073053) (lf 106115557073053)) (lf 15772475619) (lf 3162395)) (node (node (lf 122606218043535) (lf 8486258964412544385052) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217821735768159698950) (lf 130852890460196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13429788191944845590572) (lf 3342685)) (node (node (lf 101166412513444) (lf 8486403089496225153070) (lf 101166412513444) (lf 101166412513444)) (lf 12544308438262509879316) (lf 16980549845) (lf 1008913529116033048)))) (node (node (node (node (lf 1335443) (lf 900827138461597726) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9298059838636526469184) (lf 1433647) (lf 1433647)) (lf 12618104419007622332438) (lf 8523849851)) (node (node (lf 1216014783430770703) (lf 1008916280780783688) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 1062971569863491678) (lf 12416524441) (lf 12416524441)) (lf 1135030266232520860) (lf 70926620958785)) (node (node (lf 10404369013426501156891) (lf 1135009370343440442) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953575611) (lf 7231862348601457147924) (lf 12953575611) (lf 12953575611)) (lf 1099004218327990436) (lf 3375413)) (node (node (lf 1297089473536049176) (lf 8265105201110486532124) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1646729) (lf 120959433146436) (lf 1646729) (lf 1646729)) (lf 16040911023) (lf 3391859))) (node (node (node (lf 1613957) (lf 1035935127954047016) (lf 1613957) (lf 1613957)) (node (lf 33538661720085) (lf 9298185943824139583560) (lf 33538661720085) (lf 33538661720085)) (lf 16711950549) (lf 70926889492541)) (node (node (lf 14161191059) (lf 1035945575126450262) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026797) (lf 107761266884616) (lf 35738222026797) (lf 35738222026797)) (lf 122610245099679) (lf 17249018049)) (node (node (lf 6241361947) (lf 1117015862554853472) (lf 6241361947) (lf 6241361947)) (node (lf 1153027620231151800) (lf 8117459186528457113620) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 6913040425) (lf 3195205)) (node (node (lf 125905692565667) (lf 6641602578033813061672) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302181903) (lf 140752387571806) (lf 5302181903) (lf 5302181903)) (lf 2007251) (lf 3408255))) (node (node (node (lf 13355835527) (lf 954870335063883822) (lf 13355835527) (lf 13355835527)) (node (lf 1515699) (lf 16577052686) (lf 1515699) (lf 1515699)) (lf 6376104027) (lf 139104664527037)) (node (node (lf 117110136348821) (lf 1135043458626453624) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723570810909) (lf 7305577264003856629774) (lf 68723570810909) (lf 68723570810909)) (lf 15101321437) (lf 3211535)) (node (node (lf 14832607389) (lf 6198817663272125448220) (lf 14832607389) (lf 14832607389)) (node (lf 11953868501719538221060) (lf 8117450182627737239578) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15906726115) (lf 3342667)) (node (node (lf 11745435815) (lf 8486285994806401679404) (lf 11745435815) (lf 11745435815)) (lf 1646737) (lf 8121131061) (lf 117660831580246))) (node (node (node (lf 110512261177481) (lf 878307492936286266) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362543157) (lf 13153894451) (lf 4362543157) (lf 4362543157)) (lf 68725987057749) (lf 115457101795695841518534718)) (node (node (lf 14429642887) (lf 1026913083681701928) (lf 14429642887) (lf 14429642887)) (node (lf 139100905971885) (lf 130851414065166) (lf 139100905971885) (lf 139100905971885)) (lf 6778806341) (lf 3293467)) (node (node (lf 999903581552459926) (lf 6862963500321660567580) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 8117450188125295378468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127639725) (lf 3293535)) (node (node (lf 3959808045) (lf 9150593962542034059310) (lf 3959808045) (lf 3959808045)) (lf 14295916741) (lf 16443416757) (lf 1135014318682636312))))))
set_option maxRecDepth 524288 in
private def p23320 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6229cc60d0a7114c6306853097af18345eb45338c1a14ca29bc60d0a6d0df61a9837c89f70d5c27d436586a20d921b6c35106d90dae1a8836a86d30d441b444298c1e10a2650c3d91a2517262e48ca099a30f346684c158d6a31923ccc35118291df63cc877c9a1b1cfc3694c6d87a20ee2234c4691a191e6e1e78c6c8f031e043cd4d1b8cea16521b3c03906a2101c1ce83669a3301040e64d1786c21b6e60d8572811b1cdc36d408b811600440464d1586a2101c0228366995719142444bf384ba16dc5f9872a83a70e8465541cb83a600540e54d1380ba088c0544d118bea19b2687c16f04f5343623385d49a17326c2bb4d09840e341e38d86fe8df31ecc37c4d058bda199a681c35106cd33e6238817319f134060e181f899ff0d541dc4bc986a201141b44bc7978e18f45e44bdb846a2f6a67ec88f11321a4c44a47738ee61e643a14cfb8b32131267cc13119ef00640534cf58c620ac266bc6450ae91c4e66b871299bb0a6c66e8114856b08d419482b499e724b44918693125133c626c8488997f029c055801d197d33be320899099db08d415a4ceb89b228a237bc6f7019e1ec437443e787ce175263dc4dd18f51e7e3cf85b699d3329c4c84ce7824200241044ce58076053c05e80e899c70f841ee892099c300741dc4cdf8da61bae3d986ea99bb09c419e4c7f9816140c63f46ed8f4a1bb266dc0b90241336637b8cd78f621cf23b4c7ad0ed133560ef822699a710b426342b3846a0aca668c0530166029a667c6f70f621c0a384c7370e1133361dc8ccb8aca158c2ea4cab99560a9c38c86fd023d1d861a88039073a0da237ac6f50ec133260828027198f02e40664cc580420ee2661c10101c533062de85cb0cd932fe2cd83b8997b18b41594cbb86ae175265cc39f07c532de14d833c996b134c2444cab874632aa123c24701cd32ce1d08c8499631aec1a14caf81623072383c7990e0d1dbe3d9876e995b0a9c48f4cab854e081a654c14b0911329e4f7808f12553296307860b099d328e307860b0989328613585d30a6530e6305861918711e26015850703e61e241b046fd8f321bf2112c2250b4d327e30c8458993b15d464dc4cd0ee9326611c823700491e4e3c087930ae9325e2cf80a88e53004c04b44cd8f021e4a264c4cd075e13222d0c3b1076e131a2ccc5a10b320ee2342c60b06561ca2158c60b0d09094e11a82e904aa094c1588041037a02f40124c95854207ea649c23301ae0a5412a4c59846a31623afc75f0755316619482b08dab1e9436a47bb98b21eea3c6c7b30f19324619286b10689323e1318344855b08c408c82ac991b08c41564c8b84ca09840bd47bd8f7a1eea644c46302da0472643c2710689321605c811c99071b7c39fc7b30e7d32063a4878a98ff306c1b04c7d84422f1263dc40b093931e61a583bf00a20dd404d8c778e9a1e943704c75821e0212391c7ad0e4531ce06482428e631ef43984c7183c614d2637c0f107ca107a61ac609186931b621384c698d70ff42ea4c698bea16043324c6786460d12632c609054230d2631c26f04c207ea30dc6090542186a630c6090c351d9606e849c8e4f31643b246cd8d9a1c9a121c22f0485317e30586270d0131763db876098b70bd41a14aa98c1a2aa262cc7bd0f4d315e2c2866a98ab1ce43d5c7ad0f55314e2fa866884b308cc12c4c518e421ea2627c33102f5060620580e882fb05f41388180989b17d42c085191897172c3324c498bf219a239dc6cd0e75311e273849c988b139c24d4c4389e61462620c6090bde2aa4131861a987f18242f982970c351bd63db86f4987b30b43794c3b8e421bd261cc26304c21a0c2e58532955313cc29a47218f6e1c82394c6330d091b3e367872904b92a9e0348aa7070a2aa261bc1e90b3e14da61ac5ed0c352f7611a8bdc986708d430586330ba930c6119825284af08cc12b4c2f974618f45cf4bdd8c662f72616c7bd0ec908ae3138682845308a4137822a9393033c4e3c7430ddf1e64377466f88d604c2128c23304a119ae33785bb0cd525ae4b589c7058e2722615c2350c5a0ada291c5f50cda14762e5851a89f317dc33641e78c1a079c27c8532868f14742de852286870d1c1308342985317ec28c46b38d660c943424c27853e07ea612c03b0121308e213837c9843303428187898e8a153c365c6cb0f11307e10c8c1d807a024a60dc78f0e831e943a04c1984de0cfa210c6070841305e01d815b0121305601f836886ff0d4c1bf4c13807e024a0fec1e30a6d07e60fc826303f92fde1c48bf698230f1c1a9805f01620df401283e301222f8c05380f702460cb425cc4b902fd303e3d88712981b0d24281802b06c1302e281857298131e643b94c07869214241b04c05805207cc037471b8d961c6a601c55d07713006018834906c206dc5ffc7450e1f1e043874bfd849e19a238ac7b30e292fee04e8be597ca1c525fcc47107712fde025806e97eb0a6c1a24bf38f6e1e7a3a4c7b10e911c3638687b30da52fc612e871f0f7a1ca25f7c10503312fb6028809c8d530cc431386a88dbb1ec436e4beb8da22fa63d886f697cf1be45f2c7b30dbd2f8e1e680a897c311fc2f1864697bf0f9420e46a98c1612ec354868497bb0cac15c4bdb865618cc15a4bd983d214e25ebc1e30a652f5621480f508b52f4e13f82bd0675) (q (ReplayFast.packedGroup 6 0x353e6a786d0890b30242424e3d8ba2159a209c21f0155100e2b0855f0826100c2ea4e3b82ca026a388c7110f29196632c849a9c731e342b94d6988c21d52666c0b91ad1301e1a98ccc8e2700c43898c0698ff0d2463f4e3788e2060a71ac3c308c6368c373875e990700ac1df8387192e320c1b04e198bfa38620dac1a5036938b60f98e2c9c67155c68b4e319ad60482717c2b30c6a0ee2676c62d19d938b601485051b361c340da4e2b97fe06d2714c08d00dd389e6af836082ef05dc0534e2588de11b46f74d359a6a15ca1b1c0310a120d8a711c051077e026a710c74d0ead387e39f8c0c9c3b00ac1af806d07da330a63dc46502b631ea70dc275030538660e38c309c2f103c6ed4e15896210641be4e13997a1db2666c3d1199908162ab82049b3b04d46ce81309c1338241af4e1180b20d4c1cb87a29c1f00241024e0d82aa0242705c3f31aea38263b98d609c0f1b843a68d1c9c0b18f426c848c97db08845f64e0384ea089a700c4f7070137166e2866e9bfb1d0c3a386ef011a37f40674d0d805e012c1c38d0c9bff127c24e85f70c5217526fec00300d91696232842709ba0e042d284c49b7f02e46df432b8c660cac3414dfb871637e6024802f1a1b365c6868d749bef0ca409a4d75805e35d26fac2211a9537ce031853306f536be0b584d51b5d37c623a84731bdf142c28885d49bdb012c01383891b2e37ae3688de98e9234726f3cd611b461b9c3bb4de58b26378e3c086e49bc301246594ddf804e01246cb86d30da21be436e8cb29bbb059464b4ddb871e340a6ecc06b047607bc0e4411389ba126a086c113021a09ea6ebc5570aed35f66b38d7c9bab11846df84d517d234ca6e9c3c10e59374614a82549b9f0c9c1594dcd86b622426e5c17702f209ea6b0c4d51ac1372610f80a89b8f02f409a4dc582e2370e1dc81350c6a0aca6e0c26102fd36fe0b38463023936f6274849a848f04441234d0f82e2343a6ddcd8d077110761f2841d07ee31743b34db9881e340a6dbc46102ca353408e4db58036073a6d9cccb17f136c6088810b04f52f965f2809e9b270d4c6c94daf9b4636b60cc8dab8e0e1b8a6d4c6dd1b45369e031827a9b470f0c6d14cb382ca32cc04d4da58172033a6d1c16b0135368621183ea9b3f128409a8d9d86521e1a6cdc1f317ed3666024806c9b2f041403642ab89a61212154c2a905562fca6cac219007a025a6c9c55d18d9364637686fa9b1f03842ff80e29b1b15842af85d49b1717f412c4d2d8ab206946964d8988d217542b083b89b0f151c4bc4d858eaa1dea6adc351077134661de8d5a979314545e44c779a320952075c3bf0a5208841ba8c7717d90396075801301c9360e23985d499ff1974328846919fe17526c0c3270f0d35fe38d86f09afb0d441b48d030772142c28883e908de17526bdc3f3019d35e61c28d778a0e0d826bac3f306bd35ce022851506d935c619586330d1135be27985329adb0f146374d1d877a34726b5c6fd075535a6231875f0e0204726b3c5610abe35961ff840d0ba9358e29f83609ac3117c2434d5b8a0e0e146ad4d5f8e921cf26aec50707160d826adc3610a521cf43a483749ab300e4207839c9aaf17dc3344d558e921b426a0c7411a8135266a48d529a6300bc6984d41805e35026a9c0b9028604726a8c0f701f600926a7c6dd0135353637e86e30135352e0508be5040915b631e85788ad70fcc017856d0ad6122c3b98d249a9333646924d47803202126a2c1a50409350e39e84610e5935062818d2497f30f545fc4d3f9a0634f62fd851a873b0e746814d3b80b2009269cc42706f534de2ab87549a6b1cb43c54d338eda121a698c57318363492697c03f012134b611082049a57117c3af4d2988c2047a693c50f0a2e1752692c3f306c534865f484611a420472691c72b0f813486005872c9a3f118466d4d1d8a520dd267cc59319a71e043a84cbf817a04c265ec5570e59325e024809a98df0124110809c9847132c319832b056530860b68c8917bf000c04d4bd5840a00140504bd387a6017c05347b787ae334a3dac3d9192d1e261c587888f67183c5ea47b187b232fa3d6c38b18411e963038c6e8f470f3c611435f86920d7a1b1c34906c50d761a4835c86c30d241b0441d8c0e10723d0c60717bd184e3008612883f181c20f467d8c0619f233cc6030cf119fe301867e8cf7180c33d437786960dda1bac34b06e909061178240848b08bc122437386960dca3cfc30d17a51e1e11a8cbc8eb30f5c67c47378f5a1d62395c7ad0e551cd639b87348e3b1cdc38e47118e6e1c42380c7370e011b9e39b86e68eab1ecc3aa400f8f66003a3b5c7870ed51d8e3c387628ef31edc3cf475d8f6e1ed2363c7a50d8d1d363d2874c8e5b1ec4396475b8f621de22dbc7a30b6d1d663d085b687571d6c1d547578eb20eaa3aac75707551cbe3ae83aa8e5b1d541d5425d8e5e0972395c72d04b91b16395825c801f1b1400746c98d92003a363c6c7001d345e1a4838b0a0600ac68b4bed877e2fb2689c03906d131c63068c708457182c1154c378c1a30da359c60b0d6507f630681fc981b0e2c606438186a60e021bdc35306f51a063058680857308d415c42b7846a0ada344c60b0d111a0e305868287d70d541f546878c161a1a061c2390185095611982548a6b183429a4bd98c1a) (ReplayFast.packedGroup 6 0x1cf41b04bd789e62f5a75bc0411d6d3d1e1f983629e8b00fc04b40cd820a03327a1c4e71ccd044e23281129c1705247054f418436024a086c0b302193cfe1e3837c9e7b14a411089f69e770f3c1dc4db5816a36d279cc0d500493cde0248da29e6b117c2444f33877232ee1aa8cba982302c41e6839300be394c6088bd306fe0794196859f044d37160aa846b079a39a400980171b89367e0ad80bd08d6367c71f4dbf827636fa798c2190b113696082813b1b493cbe0258d969e5b0e643cc4f2b88560dea794c34b08be0eec3964f2789760ac26dcc043073236e26becd7d1a0538561e18e149c5738ac1b04f25807e101c6814ec582d60f0c26a845f1d893c8e1c18b089e430f0c04d4f1f8076025a714ce290e8d3c761c48d1c821b014c668810d1d813c6e05c8be69b030bbc6c04e31854e15647184f19817a04ba311c6230c8d3c5e2f482429e2b12a474c4f13819612047434dd18bfe03746e84f1185ba06cc1204f0f851e2792786c40b04a93c2e22380e09e1317941214f078bbe0902782c5f918613a5e2ef8e969e071a44780c61f0cf93bfe19382b89dfb187c189871f0d9a1ef43dc867d09aa191a5f2c3c517ca34b277dc6250cf93be614985fd038a095a77bc29704a93bd614b85f318613bce17f84a09de31f84012410d865a043275fc0b51d7d31d601a8c749ddf19c420c84c49c0f01447034eed8bde186a762cec509613bae373878297cf05b46448be701413ba617b83429dcf057c76e4ee582aa025a330c6610ba93b8e0a78c249dc3082c04b4cfb86a60f2c238842709c233ea4f7c3c313dd3b7601e8edc882700f410a80928243118415381210012104a76fc03d1cd13b7610a809697df05245f7495182a6254276dc29504a134e61e78d389db3109c7464ed780a2347221ec461024105a6250843d093d0136026816901353b56087808a9da717cc6494d4f9a9e01b2768c675126916563c085949d9f006c0f3837e9b3700a46cd4ecd877a3ab267cc3bd19f23ab2765c4d702d619d44de4ec9878e0e5402c837e9d8f13cc2984ec58f061b9c04d4eaf878e3aba66fc07119be0332037c3c500dd35566aa80709d8711840b2811e9d83014c5f14ebf8066024a6f5c04b071237ac5fb43a7874a002c1d38121054e1bfc75ec71b04110486153814502413aee0aa8db49d730a4c1284eb784920722747c5591d1d3ad6289850d0ba93ace1eb80a6998b05ac03742af88ea0abc66244c7877e131a397c55704220a9c1d5872f0dfa1c6c09080091bc13a8e10d8094961313845844a3d873e00cc05a83c7147a3a8a731c461027e04721cec033073932ae0a584d508be32aa209cbe9181e047c10181630825385622f875b0dba13546d1816b008e3852263c7490dba0144731809b0832131a758c3c709ce3abe1c983e29d5b012c1ba4eab89be0f8a754c745099a15c2753c4d911f93a965f88a429d470e54750c0b507c53a7e2e885bd09e60da420b47a386a60e3c3d147418e820d7274ec05f1d370d4c3d14e9981e21e821fdc47f0bc60fea33cc61f0cf13a5e14286129b4f01846d34e4782aa391a74ac27503f53a4e03d829f02293a461e383c908513a3e33a85909d1b11941e784c486db00fc1b64e8987263a22745c7b308a13a2621384509d0f0f941fb4c6d86463a1a5f9c35318d913be2778bf2883b03c420e4e8785360d02742c1cf0439331666281349b6b00cc0484d5d802236d2584c3c907c52bc6628824495df00c46ae49ef82da325a4f5c3cd014d03960ae80e493cb17743094981892617dc332497f89760cc434342db85b62bbc2818af085b7141c2828b0885ab057c04b42cb85aa0b6c1658a0a92fb25fc4f1897d057a26024f1c97f05820b1c4f2406f8092353c0374181846608e40c0497f92fe278c16889ea93d33a144f789e9057a27b2742ce8513d60b244f24e8585860b4c4f14e8389521072740c65b094530865f486dd078630825ffcbff037103e607c80249267150c499478986921e2273fc6cd0b6d39f625387a0814301441df80a09cf701440248ac09cf301240374e778082038273acbe71911131e0b184c69ce72f7c08e4e718e7e35d2737c461091139b602883749cd70cb41134e69816202426efc13b1bbd0436042808703be0432733c3cd07c5399633a84b29cc701441b94d1f9a3e0344164848a9cc319142454e5f807e340a6a9c4611aa539763b9848a8e6b1cd43bb4e5b8e021dda103c2a70ebe1c741034e598ee6121a6f0c55704111e1e02583728dd3041409d80b9019e1ba436e8be91bc119be008801908d6055409a866f012e127c19482ef0f0d30ee1228c3b021118ae61f81c8826711c409946298c5218ac1dc4e178086385a33dc31b0cf5395e008801b03a132363128c8c9cab0bd41a04e5380be0f4c0544c738c3e19ea521c5e305120b4c6394a3d80b20df421a808484571a9c19785a3045528ee2cc868293a30c0464942b5824a0ad24e7ca3b13a2273c29d89cc947728f42a48543147528f6521853f14793946008837e996b117c65a46cb88ca0f541dc454f8a9e1b2c3a84e4f86621a2232cc4e90cb139360aa80949c971274251845d0c763926396878b0ae937de1d885a18b4213141988682997f37dc65f4e4788d61272722c3b70939390e01d815b012d365e0138d969c8311c471fc14f197d))) (q (ReplayFast.packedGroup 6 0x8d4119891392262464164892aa03b00fc10c901ca03f0d4401f8c98881f103c72f4fbf846a08e47df4d3b806634ea71bc26904da08d411c812f1c6e3d7a80ec237046614540e8501b811a39e280cc211074d34ee11b823906a634ea605c155181532162388c849eef014c7bb499193220b244c546238bca188a6f4c21b012d35ae05c8db6981711ac7af436b8f161db42b9848709fa0fb41b5448d82961232102c0cf00120812212c4f70a65030621280c08d47190419b86a28de33e1c60580011bd21e2a0fec1fd1d8e079c0e641b7854e118c6b58f6081a708fc06986f10e1e06da7eac3ed1cbd0fae7ea835e818303041f545a18762137421185a0a02f1c6c1024f1d80963c72800c1671b7e118c80049e38f02278a4a7c20d129d405623881730261054605e8150929f0a9c4a7501388c204fc6784deb805207cc6f54d5f80963d4c6af8c0ca02318f47e94ecd809634622a7c54f1d9935561c4804b03e6355468e4c81841e012c2a983890a0a34746408572891b19142464d238bf2096219ac3351a453dde1a8803919310e9e23083a71eed403e2c2849ea01b0e7c086500b89ea159c2dd851aa01300e41cd810ca00f211c0d88850929f06944a74fdf841e06d223ec47d06b93d262818f489a0f08447ef411b9a0e046a802c16109be05fa801c20b1f0d05de1eb81769c6302e40a08e30a0031be43bd84b29fff11040454bff9aee141c5ff4ffd873e3d0a7fdc60f08a93cd63318f348cc3196c79a46558caa19824d5c98f13561a444d64ff98b7a159a7fbc11b023e00241d482089feb01246cb4ff39c6e04d27e8c2fd01cd0ff60288d1887d70ff41f54f3f88ca1e6a5efc16517be398a497c39f125d39862058e60988f102c62347178e9a1c5a1cac059072a3cfa7e5c1651f950e8e1e484df1fa10e861d083a319cd3fc6270879a9fdf0f0c6a74fed82ca398a732c3c508c605b47324feb82d6388a7f4c3d702e6029a76ac39f1da93f9e1cf8b089fcb0fb40894fe382ca3f7a7dbc2331f6d3f863de867c9fbf0a9c6f08009023533ce0798114927f19c467986950d2e24fa7eec39306fd346e1108d1a9fb714246984fd987861cb27cdc63d1f353f5e61f81ce836f06940db4fd58e861bbc0694d439a8635d27e9c5530ae1353e0248d4e803f007c00a80e89fa311942634f878a063e1a7e7cda71d353f362a98d169f970a9c6944fc98aae3ea27e3c49b18d710246354cf18c7a33c279ac46b02ae127a740c4d51e6905760ae84a29cc305747404c0b8aa6302a123c3f308be3982020c041048d3f161dd8f629f870d5c0d480249f8310a42284fbf88d604da7dec10f0816116a7dbc29104f535262308d489cb7017c1e9837f1ca7394c0f48e6a9aa73edc72d8d529f77326c2bc4fb98aae1b6a7dbc46107e6050c2434fb5975214a45db4e4988c239227d9c60f0c1613227d8c6450af13ebe19082269f5b07cc0da4cc7827a041411f8cc69f5702346cb4fa986c23ade60d85769cef387c369424982b2092475b801f1ced37f62a983bd0e5933de01581051aea0fcc0a48dfc938f35d44e38cf69f4f1b041a14e498c8a3922200c3250d0d02fe20080be8e6b18fc2bc42e18e6a0b827d2c15f012904860a281209f4718d415b4fa196ae368609e82a71ec102fe05f8da09f3f1b4c39f8aee9f3b06a427d45a586a61692661c14f017a330a7cdc5530ae916962d286ca9b8f053c6e34f95834a3e52389c7131a893e6617e81ce9c07087c6a2427184e2380a7cbc4cd0af13e562848e2a9f270c8c17b833c9f23174428c4e3188c638c2684cd0902353e3e1198237039d336666c8dbe9f1b155c7944d77806235da7c5c5571ec505460a881349f1303cc13d4d458aae083c6a24f878aa61b6a7c2c4611eed3bce26186c29af70cbc19086c299ef04fc0158105017235ea642c3d702e633dc09b44cf8276321221ac4cf086a132a724c5531c91367e672814f08d6390c7798d9e9f07102c6cf4f818eda32aa699c45f09aa05241f98d329eff1374232815f09393ade10a8eb69efb054c10e46f7820a36fc09d80b90ded3dee26685769ef3118c6b58dbe993b32ac3228c9c9eef04f43974f7382923dca7bac0bd029e038a7b9c3f31ac139ae5e98e6b1ca53dc60a9817e9edf053c78c4f6d893e128c20484689ed713647b4c337033905a61d7816882ef016c0bb4e5987e639646ba4f679aea33646a94f658a0e06947154f6388c61cb26e9c45f0ab2374a7b0c46302ce047a7afc239046a04d27aec4e10995360e23a8d829eb70edc2c44cf98a5233e27acc017004607227abc5fd18613d562dd85cb0a3d3c4e30780fd04f5346e1e08d1a9c5700c47154efd8d1e3bf261dc283187532ce09d8cb29b6f04fc6db4d49805e3522747c5eb1e252f961108be4998b0f0c66249e387823a3a165c2cb13c534660188d189bab04fc6ea45a5879e16922b5c3a90ad53c462f08f109d8704fc76143a7801a0e9a744c4e11d111ba601386e89cab0a4472a4d79806235e2692c02f1a493c1e1428f069e070c4c7814e6d877e39b277dc3171df5323618b8c8c9b4311b46d046db8db60d82760c0b31d8127462fc89d0929f1564104494d929a24b434d894e98ef31dc0e54f53870a347225ac67509693d46190822c9e9f1c6c6f044b188be12c27a6c4d31cc93d2e2fe85189e93) (q (ReplayFast.packedGroup 6 0x6de0698b330ab62f141dd834b08be13540db80b1016a2c04565805102d63cdc36f86e10dc636e43aa874d0efa2e9c25983870b1a0dd20dbc0d31666156c5e2803b07760d2c0488ee3206204e45ad8b9b0ab206da6fec45f1bfa3e022adc0d31666156c22f846317721ce66cf8b5a8ab7156c36f87391fd62c0239cc0d3166600ec1dd834b016239a4771903102722d6c5cd872f1ec1156e2ad839f0e721cfc5d38acb181a3d862d58bc28e73034c6dc8b328ab7034c599855b081e2e9a2adc55b0e7e1ce43b780d31666305c5dc85ab20622f0c6558b9a8e7302d450f8aca8ab702c41dd834b01a62ccc60b8bb90b563b8c8188bc316b63e145cd41998c42059c7b084b30332067418b82c305120cec39c855b0e6d31f6238879a83730e6458440d39f2a31f45d3904d07322c245dc8e5f177e0fb40698dd516b5034e63e8ba7209a2ee47ca839916122efc26a879909fa397c1f68d2f0272304c105803f15322a740a98b9b1f8a2de4016823f01a604040828acb201202140458b01008e07bc0dc8da90e153f1660f8bc3091a19147dd40d3841600b40694e079c0e261a7cacc7d174e0e640588f95016a2b2c0828bb918fa2e9c1a88a99153a2c040248e5f0f3240fc1f685fb07fe2efc37483c916b611c46d983b91ace16c27d8c20f1a593e561ef8c7d174e397c63e8407174d31f663e8acb071631f45658f9516023ec46ef8b5a9f6331f41f58aca9f2b31f456581051f2a2ee40588eb11762092460f85ab16f235545e24be59b2a2f945bc4c7d98fa2efc7ca8bb9016a0e7c7554f978852116263ecc7d027236d263ecf95177231f476b8b5a98fb02e42318c7d1f2e047263ec6fd0dc63e545dc80b5147a059c5d8839f1ffa139c58083e301420f2c63e4f979912058c6688b009f2b3ec47cb8bbf147a3e547054f979f620e7c7cb8fb195963e7e1c58cf69f2f02d45844f95870a2ec278fc409022535de10d8f1e943f2c041c5802b181a2f0c1f58c2316b62de46ef806f1b2a086459981ef02b605645dc8b9b06c20d7c27e853f07da072c1538c3f1d861bec37e874d0dc639b479b8bb11d122efa037c3eb16b600ac1c58a1f00de16ac5e24c2383e600ac1c580b116022ffe7cf8e7887d70fac6bb8b7903e62ffa1f5cc231786307c1f581f316f1308e1c58c0d17fe1d0c0f98c0916f200f47068bb91f06053c0a98b331736382c6fc83f3177e2c0424683d708e205cc64284d118453e0e01e80909aef00ac1c58d771b2a2f0c0588c0d0a061d143a384cd011a2c04024806d1b2a2f0c01e81051666262c04b8f831736082c7d88bb89aef053c0aa8b3319ee2ee25ffc02b07160fac50f8bff0e8e023473c80b116012ffe6bb835f16f236540a7815516660fcc5dc4a1f80560e2c5e180b1181a2c0480d874687d70fac5bc8c1f007a262c5e180931c1a2e6c606850304162ee43a286451f2d0fae7718b3300560e2c1f580950416287c7518f951785287e1058b9b047e2ffa1f5c02b027205540a98bb917360fcc11f810507d501be0588b0102ca01ba124d06b04162f0c60687450e1e140c015824920d230747ef8b7884932f0c6068747011a00ac1c580b107c20f7c58080491b323f1473c8c0502022ccc0f78b791c8609243358bb917360d0c3228a1f032e28da835ce33178541a60f98b79183e30745e1820b1c65410e2fd84170ba230a2326c1df2085192632485b30c993c3614b8f0ca0cf08cc149827a9417070477a42cd85ba0b345055041875e0ec431c4a0d857e0b5c1678a0c9f8b04146cc439180720e4402c80889eef1a5482046238592188a378c3850de132fe1a58fc48def009c37b4985853a26122f5c0bd197d09162f58244818311cc0604e219eee4022154c2310551337e0138cde9bff0edc6ff49e38ab2388478e47519e3a14a44f18750a0cb07cc7b250638c5e0ee23dac3d300be1ed268ac3991a293c6e1108f1aa0c30f84612505f83e60e2c6624d55805235521cbc39718e941760588c16a0b70f0c36e872d000e368a82ccfe902c137f61a58dfca0af0e4c74e505582ca258a829c5830f3141462878d648e1b01c43868fac882b10540218dda9d430e6c750504f8716377a826c3991e493b5e05a8eba9ab7139c235840709360e641b285f51a2a356c2c0903688fb140c2a983490f1a1cfc3aa847d1fa5351e0098d4699a73b5c669904b8a52154c1de85929f333e640e650498b460cbc3414c4b8bea312c29050479e42089a822c32d0459410e1968f12a0831a343498a28a07f05246d7503d80a2379a27bc35302aa11ac27380c1077219bc6ff84f706fd367e2058d9e9ffb02cc7fe4dd58172375281dc4fd06d9091e0a68246a07300e46898d030bf640de27a851a9e7711c41a98f3a85ab086c16a50358022018c6b78368a067054c3ac503182b23092755c3c91d5540be0b984caa05b00cc7a0502b92f6023c482498b82a63b724c3c1651c45261635f8c60848b0a0c064824492fb14543b042cb92fa0b2c4c58985057e261a4c5c2cf058a262a495c68d12553c86054832d014d339e0248f208e3b1c0438e8ce687a7017c1e9837ea0531be408e502784d6097c0fd9022a04b07cc52b5023846e08cc01e8219039140862ae86ca93230414472495b846a08cc4c8898692a704ec5374189831206340c2898e8313256c0c489529233) (ReplayFast.packedGroup 6 0x47e3da8e5a820f0efc5ca833914fa29e47058b250076024c08f8c11021a399c5c88abd09da041c5cd43bf879a11e419c83bf07de2e3c27083e30706082c19c8fe7157a12b45fb440f8b46089a1f8c38717210fbe19c81b8877f025404980110076416219cc0b50119047631e8cb4811b2af419c8b8f01622bcc01583ef17260e2c67b8b25003600ec5c8811d077e2e541e484e1130e1d2c3a986f90e7e02343738bdf06be36645a683ed19850ce60588339157a0e2455e80b115e601241f88e5f07da0fbc5c9840f164a365c0a486e9020a1b446d78b4d172a11c41e484e1098d0fc61f88abc895b082c10c906516d5106e28381f31c550fc61c183ef17260aa43878b9487df02d40588abd209a2e3c081838706732e4400dc0bb00362e4a05dc3ef209a2e3c1c5810280372bcc1c983c700362e540b584d5067210641be80bb00b22af470a85ab0e061cf45cb8bef181a2c9470b8b8e86730ce41f7ca3d157902ee5ca8393078e0dec1be805903d62af479b86e11ade1d343cc80ba80370e4c69c8e9b03d6006c79d8cfb0849006e1c98e9b00c213845848d39084e11e45798b4d027e006c1e28b990b5a16ac2cf859d17360d0c5cb866b099213644d5863d02f60ca404789f3140207fc50d401b87263a6c0238e11157a37746db86df01721cfc5928e17171e0e2c00d40bb971e0e2c05d433980923b1200dc4e11a723a6c0f5801b00221494213802b00ce0d841af84fd07da114c6138789181a2dac5cb821903990aa6154839317210aa61548399171d0aa61c1811d894a047405d8af30ea607d63738f3683e305ac7f7419b80a2307c75f819b16d6082c5c78f530e2e34b20cdc7610b063afa0ccc051070a03aa08fc39f157a0e4c5c88399171e1b645c98e0b164a00ec0498107173616bc2d68b971abe2e62083c02b1c162c9461281391c120fbc1f88ee3169a059c22f84d50776041c259811f0ef5041e1dd8a7b14ee19cc33b811f0e0a1d2c75687870a56149c20d87790d8a0ce4083819a823f0d2439f8d371af22e5c10c8b6a823b02c4015834914f629dc67b8b251dc630945a6813908c204743878b95017613541dd81671c121d2c3a783f107de1dbc37c87550e0e1df4244819d09661a440cc411d879a2c241f18b9509da059c47784ad17362e644bf8ed082070d640338bc5172a040c36c8b9082070d645e28b9500560d4c1e3810315e60f0c0b58d4f0202041459284e708160e4c0ad8e430946116c2c286290d6a3412081c0b11d6102ee5ca802b14f62bbc0588af31e6e0f0c662816b0dbe07d40f881f31a9e1be439f8b6b0202040c082835f06c2303401e8b2507da179c27f8b971eea36545a6813908c6047408f80bb05512bbe5ca8aef17220e4c7588b9319ee2c947718bc3169a05f40b388ee95df3c745cc84ad895a2f92387c39f157a0e645c7870f0e961cfc6068aef172e2dac1ef8c1e8e1f0e7c55e8399171e0e4c5c8870f172633dc59284e107923c745cc803b130e2bcc05880930b56082c5fbce33172d261e7368bf70dba131c4c3847116992fde01586d10e7a358c5fb4be58b562e5a5e2cb8f0e1e2e441e48a7d14f20e4c74e84f716b51c3e1c3870f178a31ec5924bc5809637b46cb8b990da616ac39f8c0d172d2ee6105856b0272025236ccabd0db22ee45cb46d9978a08645b586d904161ce4283870fa09a2e3a36cc70f0db2366a5e2cbc51c862c943a9808d07123cba5e2cf1d177f16ac5cc4bb9957a12b61c483bb0696155c5dc8b8f181a1cf436e87491e5232fc396878717262d342568e231b8a2bca5dcc55707120eec025834b209a2e4c22f872d0da236e46cb8b24815f00cc057809283bb07740124bb18c5e1a025d3c3491ba52de61ec8c0296b7137423284271d361e6c7468b3380c2313a580c02900d52b2e5b881f315852a762768eae953715646fa4a998442334a54bcb7b054e2d1a28ec5bb0a39287e2e885cb08ed1ce60148fac8ca30f346708be28ab70d4c1e383b8882b05646bb43eb843a024a124c71d0f29034e1a88e251b7501be0698b3300de156a0dbc4711c7e371c0ba898b1c5d01be20a80d3166606dc5df83c90492194456580bf07d62d6c54b8b0100921ce46118a1f16f21cf436e898717620e4c69c806f1b291ce60db8bbf09c2307c75785ab16f21ce45d84a9781a62ccc01d8c1101622ec460f85ab00962de439ccd19178919460db81e7177d09260db8bbf04922b2c0f3c0b51fcd01be0698b3302b200ec0db8bbf15322a740478c2316f201bc0f781e7076e11bc75a858917fa072a0f3c3531b260ee40f38d8d049e072220ac1b7177e034c63d8b3286eb19442be865d1e6506de0db8bb106ea034c59981b7176210545e18b00882b0f0c20a8bb908be2a6c54b804909aa05ac64b86df0dc61dbc37c87070efa1ce45ad813f1b6e3a046b0800b0176178c0cc87548e73034c59983eb0ab516360218def06d1156e6dc8ba6882b034c59981b7176210545d3858d1596156c1f58b5a8ab706dc5d883930b1a2b2c2ad80d3166606dc5d88415174e1ce45e1c03b18211ce60b38117094a2c040be83c3192e23bc36f873f143d16360db8a3d1761156e0698b33036e2ec420a8ba707160dd651e8aca836f034c599834b0ab62f140db8bb9182e390c0ad80b104162c04028816b17ca2f0c2a98e350e71)))) (q (q (ReplayFast.packedGroup 6 0x2343c38a5d00f209ac134822d15262a442a985c91d922a1c2ed8cd3209627142a58e390f2d1e1e046826b04d208b42e785c104be16bc2e4868300de3184292878707ba0f7c485890d0d26243a2edca930a522a1a292ca930442297203cc08d0b92097c13581fb1d9207dc292897d00f2176a3c3c7870f1227744fc85830a7627d23c4c53d0a8227842c18a068f0f27dc4ef8a090b06151c50245db84d609a41168a9314ba2a0454383851e7901e612f8269011a09ac0fb85c903f63b2401b822d00f22a4c52e8a870a5208844338c988a4b02342e4825f04d607ec76481f704d208b429281c31526297454385290442277a292c08d04be09ac0fd85c91d921d845498a8115221bc454342398d1a1a3c4ff412f94e22a047ed8a8a811b16ac54885db0b5a1e1c05883df04be09a41a285c118c209ac0fd85cf046e09b411a8233047201bc292803d0392023c10a812f011a199c535813d066e256a292ca5704be09ac0fd85d30b82146c538836b0f32409429287ad15011e1e12f826b03f6174c2e087870826146c53890250a0a23fa3c3c06f0b9e1704134825f046a08cc19f866714f218fc1f889188ef30e343cc45db8ba6170469d83cb0b5602d42ed8a91150e146454083850a0624ba2edc0b50bb63a823a6c7eb0e1f1a543f345fd808a3e3a2f3c903120214ec47f45db873e3afc2e985c10ec20e7428d81c31ffd14ae1cf84e707c512b62a088d2883b00f47c7411f871a047a1f8c917057a247a1d5c4c3066203f415885cd08510c6618c80ed0d9d034e28880d286f30f7c228405780ae021a19cc35506a2127c20b4315a0821312156c24f192216c41e585a6852b15ec81b415188e20542149c68d120d093e190834483c30c9415841dd827e415206dc13f02922c52039c07303c2036c0ee41e180e60a5408a82f31d7d077617982f5012d06f61da858880e70a54039826f0679043618a82ac81ab12ac18e8f0080fb204c0124077901a0092039c29301aa3744039807d13a2324c06b83ef068616fc2f98edb09d2044c6de83b300ee0ce40de8ebe80ef016403b8fc080fb01cc6e883430d763e9c251407380e6274414a8f051b2a1aec335407386861c3c14981e10bfa01cc19184ad0ef2309c35f80c51ba201f427e874d0756112c21c810d03ba093c4ce8967136a268c2f3841c849f176c2a4896f12be25ec20e897080fb036c06282951ba201f41bc824f1b2a1e1c1f88c430e9a0eaa1f8c52b07e11e1e14a8dd1089610e40ee87871c32025a3c3c9af12ca266c4d8810d1342176420ec47f08390de66e882951eae1d344cd89b112ea0eac565844b06f11de6087870e8e9b1d342a58d868e9b26bc2a689748e1f0a54149870f0bfb035c0b042938526324c06b83ef0b7a17cc2fe8edb006e1d3451e839f0e2d1d3e4a2894b0a9240aa3a6c1c11d26024a38bc53506d50a4e14981e106460a5478c870f9b6a0452299c7bb1df50eae1d5899286f311fc086c9a9134e15244b940739f4e01ca03ec36d1c323d12039c13900e6036c1a182951b6a309404b8e1900fa16b41a186bf07be07ec29b836a80fb0d0c6e8829506a60e4c1e386bf0b5a11440fd8ecf06d60de408640738686078419184ad05260a5412a85f31db6045401b85bd0b7e3744387807d00e6114438b87b30b5a14cc764471782723b6c09980d5012e06f401283ad0766132a387cedb052a045401b813901211b16362870f11ea129c478470f895212ac49c4339852a04340128edb006e045206ac29501aa0ce21f7c29507dd1b662578e988d8b250c49b84af11e519de33b8bc7172d19de320863f179519ce1a885188a5714ac2a0854d12ed14ae4b685431329149e1a884b18b021462256c60b064a3eda22bc12f02f50fc64cb89790a8a26ca1f7c0d702290efe3478b9a875725b42a4899686d70aa44e7433984aa16fc06142a9855214f42a5854713b50aa615485410a8a2762154c9d70a9a2942097cff3025d0a4e18f81e1852a0cf20eec1dd03c2267c25789ac83c312ac25489a483bb258c4b084a712d1066e02e89ea821b036c79c410783c20772081c1df0146411205dc3831fa9015626386d08037043400d8b930672139c1f183cb173202ec5c88f4315e6040c55e8055172e154c7558b9507760d2c60b8ebb164a3de45a64103820e2e3c05d8b91070e040a086c107171e0e0c1cf81031579041e1cc801b1e4a2e4a05dc01b01762e4a081c01b02062e4a00dc01b021a0e0c387401b80362e5419c8b0880ab0ce40cd8bbe80370aa455e8db500aa2e3c72f83ed0272041c579801b207a2e4202ac10700362e4402a8b2504030e147054055820e006c5c88af302d60dac37180a106960f0c22f83ab05522af46da81391d7e00cc26a84a506723b8c76a8c75021e2d3400c805505260fb4243876d17d20804761429381ce0a4c0e08ef51862115c2df842886d70aa455e8db502723afc019810715e605ac26a83c3067230243be8f731ac212c459283ed08323b5463a810f08ae006450580e68553041c579816b09aa129419c8f370dc61c1c5f78b251dc605f44778db900360fc45c7410d972a0aa41cf8abc820f0efc5ca84d508be0ce453e8107171e34bc01f8c131c4204e41058abd05521e6408f858317222e5c2ab8f2906d5041e19c8a7d14f2041c1c1811f17220e1c55e80330219) (q (ReplayFast.packedGroup 6 0x1d043ab42b585ce0ad21fbc323064202aa1fac0ed06221b3a1a0c3e50b9e1bd41fc43298bb21a6430942438d6e1ba211ec1d51309049609282b883ab17cc50985f1146617b452386150c2e08f41218a2103aa0aec1648a19063e0d02121c5f3142608f44ae82830be228cc064822f0bde29042f68a4703160b4c521871f0e4a1b346168763083e10cc51c847f0d3a145211ec44d14720ca44dc823d031e288211ec5f1146617cc5098329137217b45238615089a28e423f843b146a175c4c98e830196266478a87670e4212a426485ef1482261c4fd823d1e223ba44f8423d847a2e5477482428653185430b832918ce2882194c5f114660ca407985ed148e17cc50985ef148209fc16985b51e2e06c406289d31d2624d2194c0f3087628d41f285ed148e113451c847f0c2e17bc52085f31426175c2e086090e4a1b343b187b91d1e0fd44cc832907ee27ec4b38647148a14fc4e943f787ee0ca630a85f3142617b452383230652288450c897d0c450fde30b86150bde29042f98a130bda291c1fb8a2105a625f4281864887ef31b4433824385ce25b44f841d5930e27ec2f98a13045e17bc5208a470bc62574064828304861c7c39286cd185a1d8c3dc81d5083e10cc51c847f07f60fdc281864a883f25742f183ed115228d4229860707ca03bc3d0841f1d0e134427883bb08be361425941d5985a17cc5098283045e16f44b9818d148a28e42198a350c0e1e9418c836f03aa14d24c9c0ed01e2257421d8a34930f0c8414e834492fb0a8c2268c3514721a74523497b892e1ae462b45878b0e34424bcc49909f10bc6092832905e1095e176825692ef070475c496f85320cf24b6c1ff143125a614882f306791dae2f789848ca3119424f44bd9b4e0e02210c5f10dd10976303825d0ed61082200d0631475078619286b112da0be417b89690436085419286b1068a0a741328bf507be0f840f084010d0616ec318862f12ed100619286b117ea0d141328299053a0f7c1f081e1080212f422c44018b3a16641a8834712dd0786358865103c210042e6862f17e63e5a4bbc3e107be23bc010801708b6038419c49738c0a076c18c49718f563a5a4b7c3df06d525b6358834292d30a44179833e92cf18340f4827a92cb3bac25949638732399a295c0b50a5525863788b588bb703bc2ed495f88523a4426543af875e0f8a4adce9d16b5191e0ef86468a6f155c72541eb8a6e30dc0f58be2928b183c306837a92872934527869b145524e61328261030524de0658242925f3f44071491f82b23b722b9c557041e15ca48ccd9d1855085e32f82170379245e2a488948cbf194c32f8cba921f0ea42b842ab88be18f4155490d8bf20952310c0b908c20fcc6ba873d0e862fa43778c091a3d16de26b8e64836b141c0da40d781ae3b6a278c5e10c4213c42db490788be3f6247ac471026123c631e8fbb02391b967c6876c8b270694716441d9ada1b943c0855904420f1420e859291df0f241dc486785ee0d02409ce7513dd1f0e4f7816d08c602e43d6d0290dbd1e5e294893c88db0f2423683b88f1330843b6478787322f222b6c3990f32414472f44d39e4205fa242c45f0ada18f426984850f211d7e2ab821119ad1c9e117831117e216d236cc5dd0db21c9c30946e9853a3182328c32519e9176e2538f030bb61082323c32d1f1116d62f282d304810a5e14b85f318ee3bd22d9c46f09890fde2d985b507ed17f61808c488bb71dac3e145d38be63bda12bc12518b103fe2f9829704ad03e607f80f88b9f03bc084454f81de0f94064841f187a0422178c2f119d914562f182430e4a1b343b187b907ee16d432344039b2a14546b9840309323cc2292c3ed2075146e0af8ea284d715641de875e846f07cc66241cb8aa60f143af412f8dba27ba05dc675200101966ef80bb0dd1011609781cb00ca082c135825f14e2011475f81fa839704bc032820b14e23afc813412f825e01941068a78825f097c0e585af04d216ac032820b04d6089c2e481ab03ee08d41198345060e160409782370a4904be119812f035e06cc4e04237839616ac2e4825f04d606ac0fb85c10b5e31841b583df04d2089c76090250bcd072e548820f00c901162e985c1046e08cc0e481cb008a146220ec02b071635b436f86e10e7e1b5420e836087a70d2c1de89e2825f097c2e08c611386281c2a18a04811b089c05540798cea135c4de406580ca023413582690bb6019404680b104d6295c03c812f204e39ac53890250a9d04be04680650bfa01e452b80b11522146c538802907a62a0436d8383070e2a1c5e18f43025e29821e9c08d00ca17f428d8a7115222a4c2e9826b203e017c29c83d28a372a440588a93079a174c2e7826b04d200f420982270ace39ac7348a7901561944543813908ba049c1a583bd0e5e29aa03cc51b00f22a4228dc5c104d6097c2d790270b9207ec630851b14e117f62ac8a928bb7089c760454f95262a1c2ed83890a9d0f4e68b8c8115022a1c1c683d28a3713f41b5850707322a0203cc4fd04d6097c282850314e22a043b081fb0bf90196046807915261e1c54885530f12019428d441d8a7e39e2032c4fd083a019228dca5d0f12295c024808d15261e1c5488553078a149404e8e390dbd019652b8a910ba61704135826d1a2e2a0480f80650a361de23c4c08d0a4a) (ReplayFast.packedGroup 6 0x8ae03e807f06ae0d44182822b091317bc29043059dea056407f422b815a235442b844b10f502b603e807f06a2008c00b83550cd617b4332862d06020c0c056830503a208ac2448875118e214460a844d107a1fe40ac81ad082e2c7c06488b089130c041818017091221cc308c3e10125122618083030046005c2f6830503a20aec1a8827f0bd2270c2258849182a20c40d78b7f0482155c38f85750e621e446468c091cdd112e1a881b316d90c161ab8672845717b403f86650c4e01f4335830110fa0c0c42c80230c2201bc1a880170d421f1c60a876f0c5621140d68153168e39bc5bf40ad8bda01fc33280230cd60c0c180862700de0d4400b84d10d2e22a442c8c150c5621140d68b6c80fb092c03f806f101602b403e881504561a7434b8817103217b43138664845701f440a822b187e201a115c81100fa2054056824b00fe0ed41a8801706aa0eb4010823b04561fb4070844b102e19ac2f684170cca203c157862d01920c1459e8b3b162a082c23084890eea155c3c9444b847601f440a80ad0496202c03f806f06ae0d441aa863b0d2219dc40c8309174630cc31e85f116760324407422b80fa113440a407d815a092c405806f0046005c00e80210d361a7c34a881710222064354862718d2201403e818b0fda112c2a3880c815b092c405806f07660d5c1a88355003a0eb401089d313ae205434f869510222064305822b0d52189c02280ad0262201432a8cbb17b617e44048807057a2d740b28b0293af092c40589d300fe01bc1ab83550c12139c40886971032011432a851493a701bc1d9849f102e128434d843f1029273e53386548497092c37ac6f5068526e625d8684933b005c01080e1088203a217ac35706a62672125c34300fe0ed41ab835313720bdc17d82f5049631c414c82ac849701fc1258f5913860f7c4e289cf106215bc41e49cf86a206bc5b649c59086229c2a588d493870d445d1424b86ae0d440118017068e146412581c8937326e400b8096937301bc17c89c307c226e24e1c3e100420ecc172813505f20bcc0378017093e270407080e9088e2fd419289b493830d4406d8b9e9373204440b81e10d1e20624dac9b51372233c34688cc93731a4c34c88e2936b237c470868f1195167e1ab83530b3e2f624d9c11916b906be80381ad035e21d2433c867114d26c64d888e30d2e23324d8c69d0d22233a4d7c69d0d3e237a10bc21711be1a7c46649ad81922cd24c9c8e10d22237a3b1cba504422bd21a0c337171d09be34c888e842f1a6c34e88ca83ab18e475a821680ff0d5c1a9899303aa0d042c285810ec609bc03f85490a8e26964518c71106d1d8e1ab83510046005c1a988d911a621546388841039a06bc5b6407f868216042c2804513260ed41ab8023002e0eb41a9826f0a921d8c305862719fe197c62481d100fe26762ce853080ff005c41f81f900fe024a3b1c04500de1d8c34a8693067e26741ab83530c1a14d432f826318311d8e1ab835311ba31c4422433f86ae0d4c3b1889284df1604022806f06ae0d4c468860d0a6214d42ce865f04c609bc46b833f0d2a22423dcc54b0a9a234a1a0c35306ae264c0ea83410f7226924d4c26f191d269603788d911b6153434c88a3133b0f74464434183aa264c037834111b2257446d883f0d1a0a6464888dc86830d5c1a983410a611dae1ab835311a231c441e434186ae0d4c638859d1082210c346884483ab01bc1ab8353068214c463885350b3a3104131826f186a31840ea8345112e20d444888990a961a3c4458449111d075661f80170046073c03783510ed6075446a8b6d036221ea0eac06f0d3a1a4446788d70892152c0ea476b90861a444224341987e1824022899306a2008c00b8877068216142c08c650bda197c0e68853107e090c0d6899d11250d0661f899310ee01bc1a8801700420d4c46d85e50ed6237434788c9089a10fc22484330ff6039c45988a3117e0a0c0648b3907120d023b5c99311b60ed44d288930ed616240f087e4934b30fc43b806f06a2005c010869d1192113421f87fb01ce22cc0648b269347182c3138cba9343225429d88908b6b09fc2da497d91aa14f445345a7876a0eb42788299049e169a256c97d095a22824bec53d12f9267e44d853d116126761678b7a9337032458f499987be0f844cb884310821a6441d49978a861514452499583fe22224c9c5ab130925b64b6884c930f2294453868d115526161a88353174a14a45ce496792ce210a3b3c7670f9d147e1ab83510046005c31585ef0a3d25f629d88a48c93008c00b86488b8307fc434425f84be1704630495d92ba236a4b6c8550a82214a4b3c8350d3621024aec8d90d36224a49ac8df0a86210a497c8a50a86228a48cc88b114a1a6c45348a990e61a5c43e486780d21ffa3dcc5ab0a611e9636f87a18df21c5468347678a861f9a21ac3b3075a10d23b1cc7110690b7e1d9802110160b7c48c88968eaf1f641ef888a8e83373444647258a7e228a15fc2bf10960b1443642bf857e0af442342258c1a09cc13b860b04491bd600b809305ee0242310c141005e1882366c5f50a311ade0f9838b17fd192e1328c868143088405046499dda18aa323c0e7125e3bd2311c5850d6a19aa2e7c29f0c8d145631385ed0d4a199a278c2991921107e2f7851887f711c41eb902e87f3))) (q (ReplayFast.packedGroup 6 0x9bc03e8139002e008418240db84de30fc137807d0272005c01080db060b3c2c07440db84960c1406d886d112e09bc03e813900fe01bc1ab835106aa0d0433b8309186617c44468483083d0c1613785ed04bf097c4d140db84de01f409c83b3066e111c250830500fa04e400b82eb004209bc19b844701d20ecc250835110f622dc0658b3b0902233431380da866f0cdc03e813904de0c141a0c3b3093e10fc250433780fa06460c887fe85d730fc13742df81fe3b742e9426f80de0d0416f826f058f085c1f087e684df0d0403e826f05be2224160844b004204e41d9813500de0d4424a82c70d5220b408c8a6f13460bac2fc848885bf0d04225849305be0cdc11985f91345124e1a0806f0926085a1a0c44b004201f409c83b304de04d4125807f00de0d5c1a888950682225c5d182f50c7a1a644ae888f0f26207419884bb056216ec28c89a08683092c44a844b00fa0b7c3e389a30bea22442a4853b067d0b7e03e8139002e00841a082de8897092c037844b092701f409c801707c20242244c13906a20d5424b85f7133a105a175c07d02720d5c1a8801706aa008432384930caa21e407488b5019629a2163c07d027201fc1a88017004219ac323849310f203a445a80cb166909be03e8139049601fc0378351002e0084137844b058e182c31682eb130203a419b88b510f2032c16886110c922cd2163c06f049609bc225807d027201fc1a880170042225444c868d112e18b4175898110da03a444682c7019619ac63482ef091222442f4884a8897112c67e426f849601bc1ab835518661fb43508217112a09bc44b46a180fa04e403f83b3002e17dc24e86a10cd51fb603e81390c4e2f723c9c87f02720ecc1a8811916be12840c284410fe1189e1d98021026a26e4098460b93261a6c34a88e2868301f4125806f046617e44d1834111321a4c447813920c10b7e074840b05bd14863058627008a32ea16fc07d0272005c01080e90bee092c03f806f0cca2674313844b0a42223a163c06f049601f43e3813906a21e4c44c8693111e124c44680cb0c922cd416382df10fd1f1e09c83b306a23d7c4a98a668f27189c305813907660d5c1a883550042195465d85f7111a127406586a9166a04c41638bdb10fd0cde037835706a20d5434a83370bee105c249844b0c16189c0228c6a866f01f409c807f0766005c01083370cd6025c177813513811a86177809681b70d4406d8b3a866f01f409c806f07660d4424e86a10f260cdc59a479382720ecc1a880210ce61aa40988bdb0f261f1c43580cb11051f1e16089b28f27206c06588208d430d5c1aa86490ce6182c02286548ce722e4065887c8c930d5c1a8835514d2273a323c06f00fa092c1a0889485d717e431682eb0ccd0d0609c83510682005c17f8096892f22d409c8017004221e407480cb092d184645a807f0cd601f409c83510046005c010866518d217e4469887901d2032c24b82ef03a221542f4c1b3163d125e1a88b3b02720ecc010813501b5125609c83b306a2005c010844b1196182c3138045197617dc2fc849d01d222d443c8481083f032c59d41b186ae0d447a540ad86ae0d4420f407d836202b403e806f06a2057c1a0444b8896233c34a88ca88971a7c34b88e08603231c34f88d2836301fc1a8844b068e092c1ab83531122125444b81b1106a31c460a89a1112506c61258891092a225c03f83511746011422580ad00fa0d5c1aa81b106060c0432a81af14e506c6125891706a2112c1258495112e01f40568497111e17a443681b116f601fc2f686670c5a21fc15f8351002e2a5c0478e0c8bd3092c03f806f0bf23bd433388950c4e14863498898892b01fc1a88ba3049615bc425807d0496023c3ec444b80fa008c2258017092a3e641258891015a01fc1d9835117460c040e883030912225430d85f118890c0618082fd112e15bc42544958496112c448807f06a2148444b8ba30ade212c24a8895091207042a48834891322441ab8023002e0d4c0e78c7109111256290844b015a0ecc0118017092a126c2f88f0d0c36073a24ac35100de092c290889700fe2e8c31f80ad00fa005c0108495111a30fc226886d0fe2039c4d64521889602b403e824b092e223c12588910046005c290889518ca3f5a290c24b00de1a4c44c82f5091314ec449444b815a01fc1ab83510d9a01fc1a883b306ae30a462240ad80fa092c03f83510046005c0568305112e19ac18083030a42092c182889700fe19ac181884b060221b41a88c4b08962242056c0ad060b01bc03f8351185d02b603e807f06a2008c00b80ad060a19ac18083030912148662681d0891301fc335830300de005c049848910aa1a7c1f0884e89130d44244820f174512261a88b6c860b02b403e806f135e233400b8611011e1fa2115c337003502b603e80ad04560c1424482fd1de91226182887b0bd2186c03f848911aa0d4400b80210be222dc32487ff0a42191c0648505167919261ab8353089e31c4453853d11b517a643d807f091223542f48351108606c45bf864900de113426c88cc8c930d441aa87ff0a4210bc2f8841711860314077844310ce30ea290c7ff06a2005c01088b70c8e266a244c35706a21222182c07f06ae0d4420f8023002e30fc0e7835706a631c446d897d07be1fa2115c023002e08ac3248c3f03a1) (q (ReplayFast.packedGroup 6 0x464071823d03b622e443e8eed188210cc226884511ba2314400828101b5046608680c90dd216ec27086b281cf1f8c3ed835b0fb901fe03f88ae81930434044806f0766005c1d680210232061411d81ad119e08f42278443100210dc24d88b901ce0324262847f09ae2d020d6c29d19210616086829d030a022461f887c830b32440864119821a02243748383058e0a7403e85f11922076a086c0890196226408682c705ea2244449853d01961d5a086c0cb112a01bc04488990d32223c1ee891905ea0972078c54b106903b61a883550be2105a063c58303860d1a044c0cb00de19c404489b501da1a3444a81bd00de1a34078831f10f2008c00b802106860d1417282e705320a6c42a8815108207243fe80e1035a031c58e40f180de1a3443c861f0c060ecc1ab802106a6222418b834303aa0bdc40a813501e2210414c8c710b4e093c1a288d910d20c8c2c7882d02322d62078c64b059217941178281048a21a40eb8241068a0c8c416810d0e661c8c3958185126e03c43fe88b508622302120c22f04c20a6c3fe80c71e121c7c18c82410d9d091614082c9045e0c842cf824f11b20a6c0ec87fd018e3c2438f87310d9e0434120c0ef105a12e446041d580de1a34444864b10f20b2418b85e5045e187c301835506a6215412088690642167c12788d904c609f414c829b03aa089c42087fd0e3e162c0ec87bd0cfe1b3c25280ef08522302120c06f0d1a265442a41d584fa0a6412081ad108106f604480cb00de03b4346889518b60a44037868d102a0d14325832300e620b40c287fc81db03b4065889703aa26a40de41d581da236c0448934837b032c44b8671008a0ed41d98355053207dc1568345068609cc18f81d481db032c44b835706a626a429a40e3887e08cc07140db80d20dc42a740898ce201bc1d98017075a008404480db089e112422187ff086e233461f88b70936230c262887b01ce129c06484d91681036e163808901b6229a044c2c7008a03b4338806f0d1e06f4463843f01c611341638875089210fc00b802101ce10fc45887f901920a0c450807d086622f4044876b06e20e2c2a7408986a2005c00e835303de022455341bd8c3e01bc347860300fa1784122844f0892110c3fb8437187e22bc45d81bd10e50916037868f01da091414382e3084222ba171c43f06ae0d4c2a5883918e214f44594287913e10fc44d42458c3e01bc347860300fa0d6c122889e81c718241da83b3002e008422685f3197618e418f82e31caa038c2e9424580fa0d6c2f0844d187e10cc3f9886f113a06f61f2822f0a0e13fc73f824481db19c4065807d00de0cdc21f888d058e1124448835b1115032e03e806f0666032c3388691066e182c224843f058e229c45b835b11a9032e06580ed11be01bc19981bd12320a1c2a68966850f237c037891906ae0d4c638825d8a8225720dec0ed00de0f7410b40ed858e032c46a807d01da233422488a706b610fc45b40ed8196036c453844f032e1ffa06dc8d500fa0e0c1ad88b70be2186c4e240cb80de1a7406d80cb01da26c482485bb0c360baa076c0cb01b601f421f82c70892167c0ed8433065e168c824897f0d0e16ec30e8633094a113430d80ed04de0c4412e883911661fd445681bd110509761ad883d11a21fe445e8887037b0a1c0ec80ef06e208c412e40ed906e226c45087f3113a2204451828703b2178c077860707ca08c418684ee8197036c03e80ed037a10fc065830508920b1c0ed430580fa25fc22482c7060a20dc450859d0e490c162ce830506b60d0641e830f8a8a2342182c99f1165032e03e8eed0892076c06585bb0c35076e45588d706b622e20dec06f0d3a01f41ab83531362218c1d5830f1176181c0de8eed187e186c63888c710e617c4464822f04fe22bc0ed835b113e113c3fb80ef1d4906f603782eb136103b606d806f0d3a03b44d88863104e06f4175c2eb118e0b1e163830485d720ec17a853f119106f6187806f0d3a01f41ab83531dda30fc30d8c71118e21cc2f888c9045e09fc457860503b60d6c44f844f07ea1fda076c0db066601f41ab835308920bac10582d7060a06f421f8341187e31c4226841f0ade2e5c18380ed06b622e4270868481db217440f88a310de1fcc30281db04fe06cc0768726883f22c4432882911a221d43fc830f0c0a076c117827f07eb290c0768bf086830bac10580db060a06f416b8449066601f42268c3f087e0d042b78b97060e0fd41ad88b907c22c2434243f5915620dc17a8724868320a40c587f8860b3bb428f42eb81b6112417583e10fb50bae21f807d07c21f443ee835b0fc60b1e2c180ac855f21941ad885e84df20a41ad882084970a241ab835307ea25cc0eb87e518e21f3a0c8c35706a6269206dc06f0d360b1c03740cb86623c9a03fc35b118d01f6037835100fe092c03e813904de036c1758305055e0d0419b8ba30196238c31e8b3b087e19ca065c06f055e032c03e8691032209bc03780db055e092c2268336819701f409c826f055e0c141a082eb049601fc0378351112e21b45d1863d1676031c06587f1088e223219bc9b11132225c347888e855f0c14175826f0c1201f409c807f06ae008c00b8355055e1f1c32a8097182a02b4742419383261fc2157c26f0bda0c1403e813900fe0ed41d6866b0cca0abc4e0430585d6) (ReplayFast.packedGroup 6 0x40e46582f50a82232206fc5f51345035603987b900ef0bd4166407381be227c039888b01aa229434f806f01fa1a9c453888b114a0a2c34f8023002e00740108195031e01dc40f833106521ebc39d8283110218cc09240fd9116227c06a88a50d3e01bc1458023002e007401086c3032a063c0cb8077103e1fcc4e882f110de0c644408c550f3d035644580e701aa22aa073c0450d5a0cec06540dd855a114206ac69700de008c00b801d00421ad445380d505760b5c16c82d30586213403b886f11023b4c3f9818d04ae207a06ac69700de1ad445380d50f7e1d7430f8be11136065c22387f281ab3c0c06a84a5094e207c07e889c80e7037c03980dd064a1aac5fa8045134617dc2f6845a81bb01cc06f889f11561aec037869303c22292039c8a701921ac445380c901be01cc41b80e701ba228a073c0e7114e032435f88ab113e227425388a70c3e032434588a5051a167c194885d0f4e0c6c7f040e7914e22ac30f80c90d16227c07388a30d7e2294146859f065221743d3831b0f7a19f406a84a501fa207a073c8a70192037635f899680e7229c455861f01921a2c06f889f03de0a6402286bf032222942ec80dd00e61e9c3de82c901aa2174326881e80e73a5c173886f0fe603d403940dd914a1764064868b113a129c07387c10f561da41948e9705ce096c256886f0fe639f477c80dd1135039e30f80c90d16020416480e70cf2217440f858b0205039e18e84af1e01037e1f0808081b70c4445a4081845e037c07380db0fba011404085f713460f94117874d00dd039e21f80e681b70f94117806f01b60b1c16740db81be0f741f6822f01b50c46452835b11a50b3e38780810bea0dc2148c7f306b61fe213fc3570a4d08be06f86b90101037e19b87d90046005c00e80211de2037c04083ab0d3e0c4206fc0df01020b3c24c87dd06ae0d5403786570c9e08bc3ea827f05220af43eb823505e230cc2ea87cd0fd6183c30487df0db21f9a148c08101be193c32b865b05210b3e06f808107661f2c24e85f707ea01bc32d864f045e1f541688291808a0d12119c2cf109108be04080df0c9e195c32d835706aa08cc2ea8267121a08bc205824b8c123fea117c3b313a21d9206fc081002e024c0488303066e0ecc0118355003a0eb401083530fb23bc42c2862308061f9c34586a70c02037c3ea8291045e3a5c31682f11b021e9c4bc87cd09961f4c61687dd1e2a092c3ef87c908721eca06fc081002e024404984030d4e1fac19b87d90606188c3f3868b0b0a008c010801d1de217e44e880df0cda1f243ee861d06263c3a190c8910d2e235a18cc3211d2e184c2ee88708523008c00b801d00423bc43f387eb0fae0a443ea85331d2d037e06f831886270c4c3d387bd052219f2201c30318ad0fd61d587e087cb0cdc3ec43ab866e1f64040869706e314843f543458046008400b801d1de202041d9835706aa0eb44d185d50fd6328c1488b94866f0cdc00b8090867717b44d142fb85f60d0a190c0d906410cde04082fb19610c862fb8318863f17dc4d1431986a20d5424c8416862317b43f342eb8bea12c2073c07d058e1124073429185d60a42186c32301e6115a182c4a5094e03f445f408186ae0d4c3f480c90b5e16b429887e501021f3c29f8767015a1f8a175c4a5094e03f43ef42e38bbe0c32148c4ab0f990a3e7838c5113c902063f480c909da02020e2c2651d2902061d683e3073e071404080c90b5e0324345835706a631c43f287d90f920a6435f86b103f60bac3f387eb03be0a3c309861f060a1f4a0e2c081075a0f8c06483b30046005c00e8021073e318c0e286ad086e3254262827503be02a40c187c91de206343e641c5819216bc175835706a631c40fc81ab05221f943ea87e7038a14ec3f1429181921a2c13f85b50e421ea41714081875a0f8c06485af053e113c04082eb03f2309c0d58275022a0314188844501921a2c0118017003a008477887dd05221f9c14589e485231e9c3d48c2d18ba0a42188c0c90d161f9c18687d500e61f62186c28515e23a5a07ec35506a603f421443058f760b22175c35706a2175c2ec85e10a32234a173c28f0c250b8e30987e6859b12b43b588a30a8e2362164c58f0cf50ab6065835506a603f421484e31de5032e06580c9112d0226064808911c50a4622284390fba1f7c23f8f151d0e1f340628cf2850f12a44624283861a0b0c19d41bd88ce06f2140c3b71bed09ae1aa846c84bb0d2c1354245a03a100a121c2d70599035634780d484830c0c4bd423d878e3f7211dc4dd1e7d07862f68242819318ec06441d5872613da0e4c2111fc504865f48120837b17342d041b3a0a6304a066c027019904660148cc6821b052c7b540c9837a043403780c9023226d427881b30b3a07244cc88d8836701bc0648119136a04341928c9104c6103c0d984f106ae0d4c1958539030a072634c883b0a8623220dec06f019204640118017003a00843f386991de106ce086806f019204644da81e10de9061644485c110a904661ee80c9021a0224037835706a604642788c7111c2261c2a088dc8233032408c82f5030a210441b81af8a8220fa0c2c2f5125e0bd42a6854511b10466064808900de23844c3854d1089036e073807c8193032422480da81c706bc41e8833036620c206dc0c9087e0434044807d06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x23ba0d6c0171aa103e600b80f8832b005c0db4107802e041a0c9c01716f1064600b90208317005c6c44189802e32620c3c0170c51061600b86ca8263005c6e14125802e36ca084c01717f103f600b859881f7005c1dc4025802e009207ac331098201da06bc2591dea035c204845a81e30fcc24340ef9a9a34a2076c2a701723422073c637056d03963858c0f0411038e2ac8461054e1c7412e40df82821f0a06ec0290d6d036e0f18aa881b334fc68940d58312063c0c5818712a9032e23a8c06819317ec1f340ad872a3b243b0839d17ae10c41c8408982b6390c235807e810304f40e4407f802e02f401d8dc7026217ac0c1893901e603ec6c7825301c101f63488695129501ee17f80e480ef005c67a9063056101ce1e3838d06fa40d41bd402383e62dca010c2fd0ba50076109801a802f064400b807d0b5a26141a8801700fa16bc011835706a616b4298801d03de0b341a381ab018e25b461481b100421a2c46d88d910ee22cc14282dd051d008e1ab8353002e01f42d6853101020f842d786bf01ce02b407e80230a960c3a011c01700fa16b44c2801700fa1ad41da83b30d7e039c0228609004601dc2f98cbb0c7201ec2d780ad06ae0d4c2d6853106a22e8c41f88d10ade214c1748a0a8047005c03e86bf0b5e02b404083e101ce03f4039807b05a6008a03dc01700fa16bc05686b506ae0d4c2d6853112fa236a03bc08107c2005c03e86bf01ce03f42d780ad06ae0d4c2d6853110ea14f443b4073867e14f44484023802e01f42d689850bca005c03e86bf01ce0d5c1a985ad0a6202041f080fd0b5e02b404483511746232419f88d11dfa14142da401d803a008c2a6899711b1008e0d78840803b005c03e868b06a620dc45289970a92228c450859f05ea3b1c42e88ab0b1616a418d80210362229c4378c7312e21f0200bc01700ee032c1ab835300461af4064807f088601cc2d68531003a20ec2a288c8803b032400e835706a6005c03b80cb004601fc22185ad0a6201cc1a080f1032e01ea03fc01700ee032c01186bd00f6007403f40c980f6005c03b80cb00461af400e80c900ff06440398741032e01fa064c35706a631c403d801700ee032c01186bd01ce0074221842f00e60e1404480c911b6224c46485db117d0326039838500f6005c03b80cb00461af400e897d0a7a231c44885db1179022646b853d11b901ee00b80770196008c00e808106ae0d4c1ef85ad00e614c403d84470ff214f43fd407b819202241ab8353002e01dc06585ad0a6202041ef807300461af4073801d07660eb40ed80d500f6325421d81df098a0abc1c28ad315a2163c06e80d8819302041ef838b00e502261ab8353002e01dc06585ad0a6202041ef80730046022422387ef0a8a1fea044c35706a6005c03b80cb0b5a14c404083df00e600741a0835b0a9620e200ec08107be005c03b80cb06ae0d4400e86150b5e146203bc077035a008a03bc0170112064435f801c802f005c011c08107be0072010c35706a21b3200bc1e101be1ad40378017030a1824040835706aa01141ef83e1182a0b1c32a80730042111c21780ed018a008c46b854b1089008e3018023110a223c45d87f7107608c418b8069051203bc08486f30d9e075c0ec88630b3e2322011c3210d2e03c2010c07700e5005e35a80170cd614540c280810766139c0c88c15058e038c01180b101921274223842f0766008409a83ad098a05f406c8b9501ea064c40540c989320322011c0170cd606441d980230ba60a5c06d8c4681c7064403982c7182a20ec2a588c681bb0c1446440178b5e020400b83df01b9005e011801706a618240c2819100e601142c28581182a078461f865f0c56038c092838516f906461ef8080830b08d431686090bda32ea092c2bf10fe08cc43540f581ea201c160886a81eb0b4415e880881bf17b4352825e80ef01fc03b874081b7007406f82c701b5037e18184990c45036e00e85ed008a268c12080c9811201bc03981db00fe1a5c17d874080ef1a5c0ed401d86ae0d4406d82eb008a037406d807701020ecc1ab83510046005c1aa801d00420d4c06f83e10b5a16bc3618519068e30a429881b10b723d6422d8451053603d44af83231f2632dc13d80e905ca07b405180c88207054c6f440c986aa00841a986c1061a032421a8e8a81bf03742d7835101b6031c1ab835301ba1a2c03b80810766005c1aa802103620d1c28c8c29035616ec1f086c308b6114414d807b01ea309c08a895f03be031407482b5030a0b8c423885b03fe21aa06ec0db00ee02242fa827e81b701cc1ab83530f7212b4166876b18e2151c42040d981b2233c143882e81b3036441384a71045036625584af1175035614887f481930ecc06e407780e6011403b86b10192035417a80df11b6150446f4077808a01cc06c86af01960c7c06f807701b503762fd833881b301cc06c889505ea150444940d980e6040c0398045024a01bc353818f032220b415680d906ae0d442d78c2908a103660c88073031e20b40cb87fd01e6065440a808101ba234c06c8e930a9621020c8c073008a0494037819106ae0d4410b85af1851085e03980778a9a01da0c8c073008a04940c7806f0d4e0bd422882ad0a8220aa06ec073008a049403786a7031e03741374125842e268c18f85f506020d6c457869f1169) (q (ReplayFast.packedGroup 6 0xfcc7028d410ee1003651e8ac70726003469c8597030a2b0a006cac307260f444a28ee703aa2a94562801b001a2ac207ec46501fa0cca20bc7731c090ce670a8d328183030419c412f825e1cf2207c2a716a510067d180e701f50fe632282a713da32b4047898c861b0f0c80c420f8a0a07cc107870c801b0a9c2318211078602e40a08c890e5e1bfc0068f4e84db18f42b8426988d603ea0c1c26d04d2060c7df42f387be2872172c14f017a0bcc17280e1061a3dba1facb5500ca2cb21f8c2110c7e3ea21f3c505041e1ce2098c3d502610f96805836884bb00cc6da80b504b90f8605a8ac2845f0f2411743cf872a2dc21dccd830ab50ed63b0839b0072015c1ce837711f224cc1ba437786ee022c48084470a82240a1b6cd8b04b217fc1b643b39b5a325a1d6c48d0422405c3ba40d3879209ac06943639ad21b7c71d42138a120d8c1098eb687572e8c54c8b9c80ff053c03f423b981608ea0eacc0b03a90dfe1c6837e8183302c060433780560cda160c6c305810e9e1a483f881d703ac5d443a5830e1992102cc5f0d0218c424d414d8ebe0534108878b0f1e303c3768204874319140a6848b0eda1dc439686ed0016033a1cac3c5072908e61628f5104710e5e64d9010801f0e94007437f878e0dfc79580111bb50e561108bfb1f610d76281878d0e7e0d747e9439189d619821c7cde320950d761ae813d8c763f92002c13d00090e0626f865085a708340d282d286ef0e0c0f7854d0a8a022c223894686eb1d841cd8ec7126103ae02880ea86e30ebc80741e18cb2095c0f080fa85231e04148431380360c4c037435588d60d521adcb2d01122d5218bc21307e6053418b418d87e606321abc9e71312023c48a435582aa127a1a9c7110ae508be23880fa84133d6c24d4005854e059411786df1c760014001811b04110d465d38d32836306c4566813d15690d161eb825702e640cc6428dcf01550d061388236850b11ac0aa8e0d050a127a0a2c14702890cfe153821107410cee06e8b8a86731374232879b0b4a2ccc199420788c6081a018c1f3041a00c20bdc0c102f50a462ac8d1a8477061412084dd0ac631ac72340cb807e0f441c782910f3225140654233809204f40b287a51c75046608c8d7f129d03060aa846b01820f3c21384dd1e7619bc6518e011bfd05ee1e7842708ca08cc11d833301f6322c19884bd02f609d421243378052009c58f432583e60c9219ac029004e2c82199c4dd1db10c9605c8141047e337a191c32705650c8620a801a856b394c1c040cb9a4e145c065429b8a220a6a159c2b30c6a0ad2148c38f05210a6e6c6829a863f0e3c3d187991a720c760318d6e8637052c17a804c826311c4098431988be416a0c6c0b9005e118409f80f11a4a35240c689c8862f19142848363062e1d141d48f7a862f39741b14315845e1d2a189c63f0c822ed2125c5b90b8e105c12543119d5234920cec1631aa5013e6678bee809b0f0c26a845f195601343b6855320b501360b5845f1956052c3b687770dba1d6c82d87091b46013404f84b30aaa0674027867b06360cd2187c20b1bad0c1665e873c83a7330436640db83a60e9a02bcaa901b6015a180c5050a062e0217dc4e91cc10be61e28ddc85eb05ac79b8dab02890bc65d886810c6203ea15ac2b501f50bae26c86a28193183c06442e785f232c2144c50d05110576205815c81eb03f42d683d90162168c07a80aa85c701141ba41d5878e0752170c3491a850b661c5841a85af11bc18a42d3878a2a6a168c5bd0b9619a213bc26704ee07ea0e0c1c1057d03e607c8428859f0b3c583816516c10b3e0b5816715d10b3603e82bf17350b0e48d892305862502164c91d12960b0c494407d929a01f449589288527241414989028473280411c8a02858f0cc403b42c1857e0b02162c9431eee292c3488a2685832e6c49f894c857f244c1f882c305a62442121c2bf13d2090c50882c5142d0afe1998a0d13d106de11f81b6857b052407842b58c6e0aca158c105009240fa12fcac300360534552425b842e23da0dac01b047e2b6a072c03b029e025a018c031034a06d415380e4846f134c05341f78e0a1c0c37c86dd1ce5016602c8396831313640b28d5281e334943b980f082db07cc1068f64820f041c0fb402d805a0694153820d04b602e412f414589ae3da2077c3bb02da0a9c0a2805101dd01d601e8c1f2046409c03a818883a300a411b41c5838a318c0e842af9252249429d8926855b287c07d429b9be203ea14cc1f316e90a5e0158e2906c1074683381d085230ffc681428fa08e02a2146c6430a0215c2145ce710e95095e2b082568513157c7ce42878f5a388a068c0b902820342142c0131b390a0e233849a84ff05542358f35093e15fc3948d9c84df158c635425f8d920ea475e425d9e82058212dc1410172069415386c70df6336a120c3d50481095e23780fa81c7051407142539316006a120c46f0aca03ea11ac2350a4a123211ac645121e075a119c27904e605ec652423186ee3bbc2c8422f8df21c547fb422b8abe062a10bc22b00dd07fe23283d701f5078e13c827302f63eca0f0c55f18d5076e32e8f1e83b3191401f8e5f06d20fb427e8d0b0919075e3228ca88263053c05e85eb0261072608281f0836f052c1708e808363052c09f8ab2802f005c20041af802e) (ReplayFast.packedGroup 6 0x22c0e1821c817f054c6da4089878607d40c1407b8dce060a026c5ab1745007e67883a904d900362d5804d1746013400f807b001a31ec270801b049a2e7a03dc24103ce003401d8159123e025c05f820b157e2db42c98b9c803f01345d1807b003e2d3c5d0801b01120c345cf40898786006c0068c17016a08cc55f407b9746007c006809901123b8c05a8a8314fe2e8455f8b9f0636006a00fc099021205f4167800d0076056404b9031123e007c5d18db5173e2d3c5d08abf027e155c02488031c69007e1e5840b09ce0bec0c08c471c8a128c1a38467044a01ec17f86550216044400f84fb186a14b4214837882132e8c006803b02b2025c04c807f08ba022408b800d0076056404b820b1b6a247c15d8a8314fe2e845b68abf173e0f0c0b58557034a3cdc26a83190dbe1b8c3c587151a6e1df46f0834f069a12cc64686250e660a3439b40e987063012026c5ab009a00340748135009204245ba850703e60772084cc7b0212006c270823b049b19142d68100821302642818241021200ec0ac80bf049a059464180dd16dd093606e8b44847703745b841358132003408484e118f60f5448f84010b5a0c4c080831300360d0c335840f042e285a080c66b068601bc10b8cea81d3079c563800d18f6079c04c810904760d1c0808099001a04240f38c7b02b204d205fc0bf07aa0e4c213837d1a72251402280190a5a1754208824d01d104d628184e115862ac409f89a709b204c62d6806e8213138401d80bf07aa053c05e8471021204c404b8e37026a328c66582e90822339211dc1e718f60f540ca891f158e079c080c1b101032b0c558801b0aae0844153850308c2191404040b7867e4062040c71d0f2a15da026c5ab009a02dc080823b172a2eec606808116a908ee1e881d7172d07c679b86e10daa01241c58c0516e9075e79b86df0df23e82080c04d001a053c05e8101177602dc026800d013202240a780bd0076025c0808b9504162ecc322815d8056140c1c58fc88203003401d81d6816f0134006803b0132056448f8097068e08ec0be80b71776008c03381f9060226dc0b28b54816f00ac02483491e6e1b7c37086f91c3e04045da81d7016e3fb436381a516950406015840b09ce057403d8101071607c211dc00d007601340ac891f017a075c19d802300920c040eec38b052d075e0248f370dbe1b8439f86d507163872040c7450e7a1c6c5f4808083070d24695404d8b56060c11d8ac7013201340be823b001a0d245618ac5156204fc0eb801b0f1232aa0ebc13f09aa05640ee84ed0671013611d8ac7001a026411d814f00763b8c04b807f08ba0f845628a5514b213540b582bd0036075c02687770e12043215ec3c30692247c55c8cbd0a120aa63c58572847700341e5839f016a36d475f8a3d0b5a0f8c76a90310272100c774820b018e08ec5da8b97042e33a43208bcf070a338a11dc00d2062085c28189248307139c0068c17016a2b1c0068e430416056c006840b06922b141e18536825f13544b2400d8b5600340978b26801b00340c1812f00ce0264270806104762e7423883d504ef0e2402ac0551fe908ee5a78ddf07122e720c1c12f164e04bc0c18ba083930f2c15e4183801a04bc0c1823b173d060e006812f0796139c0c18f370dbe1be46df8b4e8307009c0338099030609a407e83550ac6183430482770d9a0aa40e4423b85622e82097c12f165e0fc4097800d00ce0264030838b0476105e5d68d0d176908ee27083cb08ca328c11d8ddf16ad0fc60978b2f025e00341e583a3153e2a841c58ddf1bf22da45e882bd89ce03f2097c12f057a0034033809900c22ca4270838b07aa3034281873d1906131c0b2847116210d7e20b835e80c30e4c74d80611a7214b41ea8945084e138412080450b3a165c2648f3b04d6322c2ea811508a617c422c43058c7a09b45dc8578857b0034137c38b04dd04be15e8b2d057a04bc006830516550af6006812f057a3e7c5d9430588be0f0c1a4830518190af61d1800c825f003415e83f114c62cb459481d5025d0fc61d18bab151e07548278b5487a3387c36f8f36874700ac188c38b03910af6022800d07960af45318b2d09ce03f4097cc0d025e2c4215ec38704df39dc7fa4143870e00ac0e4400d857a2afc15e800d158d03f61348e470aca09ba006c2bd001a2b0415e8aa501fa0af401783a315860e1428185ad1aea01bc3a2863d099a0c442bc85510ad608bc0a18ab0874703f41c283a281fb0af40068ac101fa0af455240fd857a03f2143c0b90276059414340fd805e014456283850a0603f41b043a387463d2215ec2bd1746003415e819d03ce16b45ce8db502720d2c5cf8ba10673155c22f890700de1db467842bd833a0af45978db51d7e2cac105813903ce16b40378b2d0a0623c215ec00d033a0af45da81e7175a08045dd42bd801a067401783391d7e082c05a83cb073e0f8c26885031a620ea415e433997523afc1058503070a3ee2199c5030aae32f43c58570833b0f2c29541858aae0fc207ecda90e79003651e8abf147a2b1c0068a3d01fa16b40c28ac281fb0f4404c83930b5a139c07e894503aa05f42818347158a05ac4dd84d700dd003651e800d157e0f441c985ad06662ab456c84d906722b5c21384e11a72165c2ce81090992067455b43338b5a0616552806f0292))) (q (ReplayFast.packedGroup 6 0x8ec2ca877e81b30264006822909aa117c031810b0cea088403784ed1215022603d84a5013236e48188ee3157e006c0be808880f7129403183c501320d2406c807b007640c47718093003605f4105808915621564110820681b30d44031407b80c601ec55240ad957e0ac45934089829605ac26a82f511e613b40374063801a018c56480b501122cc47718b592062006c06c8bbd147a03bc5d74089801a018c56480d9177a02245d28a3d04022eba044cdb5027228f45d780b5073a0fb404481b3178102263728d6080c7018c0068479009202240568105004e01ac36986d10df21b746598a95008a2d641178101021a2e946868109175d04361cc81dc820302240068063015a009c024810500d61b4c37c86d10dba32cc5ac8471045e13841e48187063218d416b84cb084e058c7118bae815b02241e48063001a2cc46dc8ba5005602b45bb891f032a006c5ac814b07163f2c5f58e7881e30c4c08040ad801a36e406e8ba48113022400682b117790226145800d166202246dc8ba480c702b4031800d174a2a540228db907322cc41588065177a2d641e484e1045e077418c85b3084e2ebc1c48338815b003405680d983ce2b22056c063001a2e945648bbd007e0e641b480ad016a3afc1e1845f09fa2ebc0d9820b069603645e0406383de00340318ac9016a079c76a8bbd1662052422f84d51c16152c07840638676018c044c00d177a0ac479b808916621b7c371876f0e0e0cfc00d8cab021a0c045e0433f882a155c5e04063801a018c6fd8b3080c700ec1e4833b03de003423c81f316ee247c0ca801b16b2052c19f8baf0726109c74d8d3903ea3b3c0318d6f039a082c10c8401178233041fc433f8716320c29f8c78867700340b18165071637e41458b311c822d62145c00d0515077601f836903ba397a19cc3c909c211c402a433586fa00446f4431b879208bc2388281098a0c66237862f01f50c3e2e8856704d508ce1c282331ea506ce1cc81b2861b00fc6be429184760a443bf410988e213841e48393084e31f40fa84c502ea0422005c00b1836303215ec3c50a520af2180c5af00dd060e2ac818285ff01241ca42e180920d24167c55906c5002e2818fd2800f0b3c00383c500160b3e2308553078a0d8c0e580030e023fb2005c00b1b6d033601381051bb2033215ec2210ab237945f642ad84420e3c5f642318a5208c2155c55905c10a6e58e8d1916510a5e5a28d1916a108ce23e874a8213172c0848232851b0e4c69c4043871a010a084c3931d36018c1e48945084e13847f884c506621a0c7e78db1193d010e02181090b190a2e0b58bbc850f3b541cf84e708163ef41d78c15093509b60068ba4849b2d3c5938d9f173d08ee22f8f4c80f70f142ac807b1ad908ce1c98e9b002234e421383c7128a17240fa8fcf1d3e30e47444225878a2ecc037816b096907d66f9837c8177135c05d4181873206020eec4f51ac906862c0849a833f076c6c6418188ca101c68a8365022617d414a81ae825f0e14560412d9ea60e1414540af843602ba092c6411451045e37587151c1e033a085c3c302d604bc79b4109880a340a06cc5571a69003606c800d0132045c23c83991b7216b427085ab008a042401f8e5f0f3209041ff840d0cca042c0f18d651a4e3a7c0928b2f158e01945ab412583f201bc26c863d146e29242a289d4822f00341cc80d9008a13846dc8099021201848268e5f07fe10340858117167e2d8c0328ace822f003406c80990732397c20683ff008a138408581e301b200342708399008a397c1ff840d021641346dc8ccb035e11745a982871655042e1ea847119460492084c1e701b300342d68db9073204240858139209a00fc72f879901b23d141f684fd0416045c0a4813f02962c5c58d8b13090a37a458c4117822e2cac0328b52822f2aac09d8ab4821704240068db90732042c23c80d9022e0fd45624117801a0e646dc847901b20f2c1cc812c8217042400685ad1b720e6482680d902162b545b280651681042e5618111168601945b340d9807e0f2c6da85ab016a05842099039055a0362084c00d1b72042c08481171766052459641178132042409c8e37001a16b46dc83990796045c0a4814b007e36d472f87991e8a0fb41ff84fd041606040cf8b9714ca0a6a0cfc103165d06060c08f370dbe1dbc155806e830312145574117821200340858117026b16ac5da4117801a04e47a2820b07321e6427e8db502d616b46dc8ac31e6e1b7c371878d0e0e045c10b81351686051c5cd413589ae067c0828735166d045e6da898b001a36e4595800d1b720cd479b86e10daa01240828acb00d5042600683990212045c09a800d073216b46dc81810b562eea0c0c00d0f3213f472f83ed00de003426c8e050eea1ddc2668709158a060410b81a1020a2cb20c0c63d02a60c3c7a24135801a0f2c096ce5f07da35846f3876d1c2a39ea08bc00d021616b46dc839907961d841ce85ab022e3a8405a8db51d7e02fc220808b1dd2100c0e18b951df240e407d812d057d045e0b5800d0b5a1d841ce803907320f2c04c8ea1016a36d475f80bf08823ba410b8d47011623b40e18939020d0426006810b02122ecc00685ad1b722b0c037811182d60f0c26b83b3020a2caa085c3cb1ab50426006839d0b561d841cc83cb1d4202d475f80bf0882) (q (ReplayFast.packedGroup 6 0x5940b58b2f18f60d6a031c0630792001c04c807f14ea2e2400684e103ce31ec232818115762c8c5c1817b170e01561c3805480ff001c5b884e103ce0f2463d8465030203ec13f8ab916da0e2c58e8ddf1689018e5ba8063209a01ee0038b7080c7001c5b8809900c602d476b902d02fa16bc10b834316e605ac476406396e6018c2738b1d02b6102c72185850945018e5b6802f06222ae2009c03b029e01fc04b4007813e004c03d81e7011201bc26c8063078a026c230813f02ca001c0fb8ac717de2cba04dc479011201ec270801303ce0f2403784d900c60f1400680990452026c5588b57009218f41108861013a280436f80bd1a6e11740d7409b88f2022403d84e1002603c41e4806f09b2018c0068099045e11c418d8153015a132c05e809b18ce098c14e8221047102f61d281871ff1026e006808900f6138418d8479002603c40a980ad00de136404d82c4815b130c1958132813701ec0f3800d0112138418d84271cf611e400980f102a6027c03784d900c60f1421d82df01aa0c2c184809b04160cac36f89ab0f1a05247cd8b2e813f11e4044807b09c2004c07881e700de1364031800d013200ec0ac891f012e027c056831b1c8202f40a882e509860bbc17482c508760382056cab116ae0bfc5a2409f8132003423c808900f6138400980f10452056403784d900c604fc056401380f613841e4808900de1364006847904ae004c20a801b042e0d0c3208a291aae19a462982d10bda288c7448a270a6214ec5124013802601ec270808900de136423c809f0036085c1a181610c8208bc2be8a28813f004c03d83c904ae1384022809902a6078c04f83990f320434069409f8026054c03d81e700c60f1404f8b27154a0b84588409f80f6079c044806f00c60f1404f81891ad6012455f409f80f6079c5a78dfb1561005614d8b26802701ec2708089002a086c7a28012802b01bc26c801b042e0d0c0a5898e80270224037801307be025475185850036085c1a1814b19dd004e04c800d045201ec0f38d9503f20f2412b84e10112011406c80130022005404f88f51d3608bc238831b02ea157c2bd8ca3084614c42ea81ed1e26185c1b540d980de136404b8de90686161400d82170249027e03d806300223a6c04f82bd1739027e03d81e71cf6018c1e28349059e0a5a03dc07b013e2e8403180dd175628f420e8ac4813f01ec547808900de0114031800d1b720e643cc8e5f165a13f42fd83ed0292027c5dd87871ace036403d8063011201bc1cc879909fa397c1f68db9165a052404f8bbb08f20fd412e8ac481b32dcc2858b2d007e2a3c022810306da0ee400d8217068608fc5d58ec70a52283a04fc3971c090226022807b00c60f140068089013e2a3c06c8bab147a0e4c2d78ac51776154c00380ef16aa2e846dc87991cbe01cc59685fb07da10c40a48105004e040422e8d830742143c5ca81f900462542080c07b013e03645d58a3d158a018c1e280890b5e2eec1e380ef174236e45968027020a0e4c72f83ed0f3217ec0038b5501f6040414a40d9813e01ec06c8ba101bb066403140d980c6027c03d80510a5200341cc879906de3b1c6dc8b2d1cbe0f1423c8d6b1bda2d5456280b51d7e02fc1ba83770366006c0e18bbb0c8a148c4a4409f813e0af4031409f81ba0114031800d08f216bc0858007013e042406c409f813e018c5ce8b511b720e643cc8e5f045e2ca42fd83ed052a04140138101931608840a6801a81bb022406e85af03ce04041a48063078a001c5638049059d040603183c5001a11e408080ef013d04060228bad02122d5a077c38b0aa6002c281847f08f60e9a06ec063078a01442d7823301b9022607780890202060c2d780dd86de079c1e4806308f22b1c1c2841701ba14a463c8b2f16ea05940ca8b56830704041a480ef03ce02240228063078a003423c85af158e2eb40248109059e2d5a080c0ef0112003408085af02172e8c18f8bac820303bc0f3808900c616bc5638ba31bda36e459740ef80f602242d78bba811301ec03183c501121b9c0778101016a31bc562410181de13b403d8063078a003454e8bab00a214a4119893d17423b1c79640ef81121b9c031800700c60f14637809f83ce0114031800d08f22ac408482ad15810226031855309da01141e2800d08f21e543a3879d0ea61ddc04483c903ce027c0778471021239ec080823115810406031800d1e3a11e40228109045e15a46068b9d007e0e6411a825307c903be5588f1d181a2d4406cc31f169d027e0038062811301ec0318099011205f45aa846102ca20940e540898eee01ec031800d013202245968149013e2e841cc8e5f07da12345ca8153045202b61108982813f1ddc3a383f31e8e12345b9898b1729022603d8063013236e401d814f1742025c1a4807f08ba072a03dc063078a003404c84a508be13540b580ad00de13b406c809f0dce01ec0e588610112209203dc0ef00c60f140b5807b01b2027c37380b5158e0ac45978db903062e8a077c0ad060103661108062815b05ac03183c5052102261968e1b045901ee03d8ebf04160264006822902d6135403183c50ab2088448584ed00de08ec3bd87830e2a1b9c5ea407b81320034114816b09aa018c1e2807b011202b41cc879901b2156411080ef00de13b454e8ec7158214a44fe40ef8cea) (ReplayFast.packedGroup 6 0x16600483c3005200346dc805902b6390c273840b1b6a082c5648abf0aa60d247254059801236e401d8029001a001c1f08bb7173e2b0c049805900d5018e205820b1c95002600480791dae018c8268abf00120194826806300f200a42b4809f173a0e241d5406580ca018e00480791dae018c006809f00fe2b240a18bae80ff002403c80890722006c04f8063005e13ac72383ed1dae00a42a9807f011e2dbc560803d1dca082c79b8105028e088408b86de811f023c014800900f2022427583910036154c03f83550c763b5c0058ab8811f002403c8029007a3b9410586f080f3002403183c30052413403c8db502d604e4047809b0692155c666409b80f236d409c80630012413404c808f017228f40068b9d0ec62f9a047cb4f1d7e082c51e8029001a25845a8407980f200248268063169e0e8c55840798012413403183c3005200340478ac9157e154c03c408f80c602e409d8812811300a400685690b610196004904d04d90026032800900c600a40038b9f07462b0c75f8a3d00d7082c3788ba880cb003404d4009801a001c5db80290ad201940048ebf043a002475f80b5147a0e6472f8f2d0386022c223800d0769002603283991cbe0fb40b580630786022479b86df0dd600240a3801a8013041401380490052154c0678009003608841088d4a80cb018c003808f013a01940568063004e04140248f370dc21b54050806a815b262c5a940a1800e2b2a04ec089011f018c01480071d7e28f405f8215011e1b7c37c87151b7e3ec45a4408f82d6001c0508ba880ff391c1aa83ed0c76084a03cc3491ef101d6028802f1ea6140c1c28e2680c7001c595800d00c634545938b3100520f445528ebf147a082c3788b2880c7413458e8b27001a2cc401485090692154c03a80b5154a05ac03140759d620ff459440638092320c71a8b29013e2c42014c09d07b60034056807f00ea026402280d5005211940f181e101b900a603c8393070601d403f80ad01aa027405a808f00522ac47038ac08053018c014808f00f20e4c1c181f31bd633145d5408f80f20e0c006809d016a018c56481d1177901e603a807f015a035402280bd001a018c04c85af00f200a406e808f174a417c5de408f813201d403f80ad001a011406a85af01ba018c0d580d3128a037c07d808f0cc616142488c2b0686006c7218d230595023e03a807f015a02740228099001a03542d780dd01a6251406f80fb00f2018c0d580b503f2023c7b684a30b7a102c06b821b0686085c00d840104b207cc4b540d79eb6025c2798e50811f057c0ad808f01ae0d0c00d84010485037e1db855f0ac215f47e340dd88ca078c070819f01f5034e03c8075015a16bc037807f01aa02f4006806301320bc4069817d1d95035613f826881a72e847668baa80f301d42d7800d013a02d45648079057a2b0203cc09d016a0034564806f008a02b403f8099013e05ec0be8ab105e22b140b28078817b413403f40ad89ce01fa04ec07f09ce01d403f85af0a360d0c03f80ad02aa027403a851b013216bc10b80bd02fa0f2423281e301c203ec022819e817b23b403181ab00fe02f40fc80ad02aa059447b81f3156102f6031807500fe413404e851b01323afc11485af0b06085c1a18925121202642838762815b01d404a858500ea01fc04a83710a360a1404e8c1700c606ac1c084a3093e05a4204844301ce09642d7834305e20b0204ec5ab00e901fe03a8063000e16bc03f80b51d7e36d48168ee90b06085c79689250a0e2e7a03fc07f0113001c561407f801a022479b86e10daa018c02480e9013a022479b86e30efa1c1c0b584a5013601fc03a8007165602f403780ad09ae04440a283c7044a04e400d8419066902b600380ac817b16bc03a40ad973e050c5d4409d811205ac04d804900ea018c20a82d30035022604d809d00fe019c03181ab000e02b456581f9173e0224283838b1d360a3418e89cc815b001c5d9409d80c6001c1c980899bd62ea203fc07f00ea001c0228a8d17660e641e4830c80ff018c0d5800700ce2b2c0248f370dc21b5458081051b722caa03ac007176a01d41c9809f12b641345d18a3d00c606ac56381f1177501d603a8bad158e02d404e407580fe2eb2031c063007a022460f82191b2a01d405a85ab015a3b9c2738e431dca16bc1a180d9017a037406a80d301bd037606e8a5a81a702b460f80d31b2903860de826a817b307c10c8075015a3b9c2d5803d1c863b946ca80b50179037e635828318d63ad410440d98b8617342dd85cb01b10376307827904ce09cc2dc85c30c12095408a82b908aa126412140bd8132139c00d80bd14c629b40f180df151d02f606a80bd0b9a16ec06cc3db0315035614481a90a1a07f429781c5039902f62738c6b017a0824069c49107b60b8a05ec4e70a2611a40d040ad8b5e001c3c38b9f183e0f841c580ad0b56365409c806f01a62ecc05e80ea81a7001c17a8321022102f627083c904ae365410c8393084e3a6c0fa82810a1a3cc42fe8e56815b16ac04dc007176d022604d8089000e02640068045176a2b1c5d68ee702f6027c5cb81d71775027e0ea83c70726251204dc089147a2eb2044c089016a026c04ecc171dae36d409c800d03ce2f045ab8b2f1e362eea04dc007176902260038bb5158e01fe006809907122f042948c791bda)))) (q (q (ReplayFast.packedGroup 6 0x6a018ce4f0d120cbc0554017800a02c4018855d07623a8c7a0815300222f8c1a0800520ae00140588f4100222f8c0188ea302a63bfc00280b11e8200445f1855f0aba2f641d880a71e4202bc20a821b000e0edc1478cd504c633cc2bd85af0afa005c127830701fe012403784d906d60f74162404980122b2c4c88293168500c600283cd01f600c413584730092006a027c28f00b605fc0464049800a02c41e68f41002208dc13a83cd0b560a3a018c005079a03ec2d5801b08ba001400380b1079a10548168ea31e8204e40a9801108ee029c0b184b7097e399c1c185af006201bc021805709b2013c024405796522d447b38b9c809f00545528abf019e2ac2024cba51cb22cc200ac04b002a04b40828d5516d9010e5db8ba916e22e7c7668ac28063001405883cd056900162d58065000a01ac018878700b100c601880a1000a01ac60f80491d7e027c1c58cf7011210542d7806f0686085c26c8ce305e500c6002806b183e365401e80491d7e027c04e80451c86057c1228ee501b2022400d85af00b201ec15b8ded0686085c1c582a700320e4c50a400580923afc04f80450b16001420a8089006200641e3804300b200fc1c68e5f0f3201cc16a81030a160324050807b04ae013c02840438062006400280491d7e010c05082d502be198c00880a10356027c04e80450b1607e40f9850707160e4c273823d1eda27342978d6e8087001420a808900923afc7cf809e8063012401840058092001400c80319d7e37ac04f4005803608340d580491d7e027c018807b01ca0224002810503f207cc4df8edb12ad00c61e3855900923afc04f809d008a04644a780890e321bf46d0805104ae010c01880588093018c51e80190436086403580b50066082c024805907361d8402b8d59016a01ac51e8019009201642948db5027200141b683568093069400d850700920e140028c0080c7027c0318deb003202fc05d8058817f069410582d88177160c3bc4063843201aa024cc171dc60284071807a802713f43cc80ba8017002c0d58079009215a42c5809f002604140fc8505190207cc00c8063007e376c039831f086210ac02884d512b1018e02c834700c5004e044801300ff36e402c4013811200ec0058049013e004c0ac80bf012d004e00e8fcc801701ac0058049013e01fc03c805900f6004c48f80cd0111004e03f80490026027a005c06b00f201fc02c898b00361914024800b013d01fe03c804901ba162c04f806b1316247c03d8089009e37b403f805081bb012404f801b00f2154c2c582110ebe32743c580510e923c7403fc31f003101e6050807902be01fc82680138aa60164009801a80f301fc82680790aa601640358d17007a3b8205fc20b1f9901fe024809e80f30284024809f035615a48268347009207e428281f31902016400c806387160e4c4e64049817e02d4024806320620222031c04901ba079c75f820b1b6a154c031814f011e327403f406380b20d2406e81e71d7e082c51e806300aa2e5403c83bd1c91018e06e8a3d00c637f400c406380b23afc1058a3d0de2018a024c05901ba28f475f820b03ce0d4402486f100a903761cf8067001902fe1cd8e5f07da3afc10580670aa60d9c0f38db9001202fc00d81d909aa014205fc0bf00f602246ea805081af05646da40d38b7e3e42060c0c102f5033e1de8385055503361c589c6809f13546df8167009d02f62ab875f08c20922002c005036902ee00282da815b001457e40a1800a2be204fc005154502760028a5e813700145724099800a2b8a047c00515c102260028ada80ff001456e407b800a2b9a03cc00515d501d60028ade80d700145764065800a2bfa031c005160901660028af480ab00145854051800a2bea024c005160d01060028b0c805300145874019800a2bda007c019008100360048ffd001a02d4755400d801a01bc0028afb1dae2b9c002836715ea0d241e085af15fa154c7bc8adb016a0a1a006c00515f60f042c5868b0cea139c26b8ed702fa2b9c0b380bb137a2b6c205820480132b0c0028af9151a0114019900c800f02c460f4005805200340028007001241345d0834909ce154c1e2800f165a056c0318e42801f00140068007001241345d08029001e2b1451e80751755003e002800d000e41340248ba0801b001c014800d00a20024007800709ba11941e481e7209a003463d8b2704ee2afa006c045000e31ec0068099209a079c0bd8b29173a2b04024c26f0051003e1c28d1d06ba1d2a004c007000a003404c8045177a41342738c7b08ca0f240f38ba516622b240bd8055175d001e0068007176e00140038bb30012001c0f38ac28013003c00d8005000e2ecc01485530012004e1088d168013001c0068009173e2cac18f8ded1751003e0078005000e079c5d9400f800e2b0c007804902a600a40038edd079d003e0038b53000e004c03d8ac305f21b7c37086d50df21bac0248215007a05940038097123e2cac09c80b9004e033426781a3001d004e0038ac305fe00a2004c0071b722e7a002c059001203141e18029001a001c6dc80131c8605ac1058ce70dc61df4032824d174a16dc2a9806f05f6001400d406582d6016467386df0e7e30340144013801236e402c804907861294014800d000e02645db8b9f0aa60d2479b86df1c6a1d545a9845d0025) (q (ReplayFast.packedGroup 6 0x17402a809304f60c0c17e82f70c3240ac152847f088a23ea032c00507ae05e41fb88eb031e23da021c22704c607a408a88e5032e23dc35f85e6805b001402880b11cd236d469780111d66058c01684e51cce0e0c82b8042805b16c4014c00500a202c41eb85af011a00a415d81610686100473482bf002200b202cc00520ae00140588f23000a02c402c8fe70011014600280b100a23e0a02ccba900b2012c5da8061981a1d1c7d58b2a80b3001405881b9173d015e28381f312e9010e004804300ae00545ac8ba51ece2cc202ac267022a092a028c00501b2033c0b040419dbe0012016c5ab015e0942014c005068a023415d81610b0a0252013c0050162036200fc005190a1d640948005202a055c0b98471026e0f5c01240198b9a0c3a009d0570009003682e800480173ff4002c09f003216ac005806f015a001401d800d0c7a140c0098009181a1d143a184cd181215e410580970272007a009c503001a18f423c80051b72043c1cf8013016a022c0f38a3d1b6a3afc33581390416031c51f88f1070a015200cc07f0009002e00585af0159004e06b80048017002c2d68064801b028406484e7000a102c0ad84a30c76305c05a80091c86082c6dc815d00b1001600680a1011200140168029013e09042d6806f0b5602b404e814900120414013804500820064025838900da1b4c2b6876f0f1a0e64009801e80830014030809e805b00a404f85ab0b5a00240448149004e0164056806f07e60e2c1af402983ce0016016806b00a2027c03a808f00aa0e146ba8745099a001405a8d0d0011001600280410a0616b4182802880eb117c03b80750776001404c85ad013618f4002809906920cca03bc201003101ae0288a3d001200b41c58cf7011100b6016805880a30034050402d80a20034050809f001a00b40048077073900b6022802d000a02b42d6800d079600141c68e5f0ef217ec1d2806700f207e469e852d06fe0dec218806b03e613544ea89590c7a041404d4079871a397c1f680cb01121bdc03d402d80320034050809f0b5a00b41f683bb0696117c00280ad00de02240a48e131c0901de1e58f2d0b5a103400283a5007e0e6405a8db51d7e3a847748441087e022c6a381c3020e098403b807d00dd00b61cc8e5e801b4134044800500b200340048045005a01e404e80ad00a207246068cd900f501e6032847900f202b2006c39f08f20674033800d00c900b6016818100b100b60f38465079203ec04f856304820024060855108ca0f2426f8005194601140168c6b0c763dfc05683870056140c7d480cd0035030602280c10031036e282835307cd02ee1e484df08ca328c2d780e0813f0194002800b015902461e680a717c6343c11180a481030f0411d405f92463ba4474402f879a03ea016c4e71f8d00961598171064e02aa004c09f001202c41e68ac7011a307c0398ab9157e0094561820d005a2a947718ab102421cf45e18d79158100b604f80b100122b1c60f8ab9011a08fc0128ac300e62afc05d8ab1068a2b141a885ab159100960048ac700e62afc1a4809f0162307c55c808d05760f3460b8dc5154a2ac40a080b9054e00b40d2820d008e02a4053821f02c6046c101400981022b1402f8ac90aa600bc0048025013e02c4609820b007e39a40488ab102a6327400d4091805e017c0048081158a2b241e08553004a027c0588c13041600fc734813902ce34843c58f9b01d201ba040c09f016206e4012405f804a027c01780b11826082c2d6811f15822b0c03785570c7a15d43c587911e52302456280d920262ac2017d04d004b027c55f80b1079a017c0178383004a006c209815f157239a40088dc90e2500be7a1809e804b027c02f82bb157e02c460b8aa5005e0094564855301022ae4284801d0db5020655f809f0162017c60b8aa5005e009456490031839017e04f80b11586017c55290311dc600ec00d81b11562024c10580bc80bf017c561809f157e02c46ba87450e861c6c60480810036091c3108ac501b22ac2040c09f079a2afc05884131572142407780111c0602a202fc09f157e02c41c180251cb604ba012c09f07b22afc05880ff0036017c05480a7043e058c1088025154a3b8c60b8ab10362036c56140258aae027c00d821102c602c4062808104be2b0c18b83f315723e0c01e80ed156203640918ac5004a13540d183ac8103027c00d8dc51562051c076405f813e2afc07f80b10022017c0498091041604e42ab8ac10a060e140408aa5005e1b6a040c09f01623b8c60b808081ff027c05884131572027c1ec80b10a1203bc00880a9043e351460782a881df40c4048815f02a62b0c552818d156103a6276896281cf03a400284e101ce415c03980b1000e005c2d781f905760d0c12d80eb83e62dba074c00509c2039c82b8ac081c3076c02283c908ca03ec070822a81cf0f340598cb881cb14142838bcc81bf09d402d828e81bb321419583fa81b30f340b98c8520660c8c05540d1a06200ec1f540cf8162104a066c2110193001405640bd854e02f205fc3bb07822eba05dc0b9005e0fcc21e8d9101a102be131828e814b09c40528237051e048c0f28024811b005c039c005016206ca024c32f00ed005e00b801b0ac2001410d86530b12001c7aa4017800a012400b4063879a0d045f140498162146c00d4017802e) (ReplayFast.packedGroup 6 0x1d2478e8ba480232e845428045002a004401980ee802b022c00c8be920623b8c00d8da1169d0046004808b002201bc54e801480230024008808b00321d6c0408ba5000a2db406d804c8023117c04580190112058c0b380ad01362d3c5ce80111dc60d2c1dd80af01262c9c0a9820b0036005403782170c8206dc5b68007197a2e8a00acb9d011616b400280151749004e0098b9c8033022c00c806f004216bc5d14021803201bc2768021174a2a740588b9d073e00240008c8116d90066010876d0d1600945d19013169e016400c8ba0804b13640108ba5004a2e84270801301ce01fc3cb402580422e943e2867505d6005a010c5ad00de01343b6901300422d3c0138ba08043022c3b68019823a04e46128149164d003e04480e1021100060338089008203fc003803d082600140068ee30802003c00085ad1dd203d400d806f0042070400c402180ea30fc15f4019800a3b8c006800109c201ac1ee80ff008216b477480ab00ce001c01e8413001e022420080b3003201a42268054803330fc0e387168003001c2d880ff000e00f42098005001a3b8c059820b008204e401c84ed01620e0c00c800100962eb45d78f871739006600d80390112008400c821f013a058c01f8d17173e02f45a740218aae2eb45e083a907a5006600c8bad00862f0200ccd17173a010c5d2400f8112061c27c866b0b0e19b42d685f900f601dc0fd800f0211001601e80b301fe082c02081390826001c0338039011200140608021030e1244173803101f6035c2a880250b6200642b386a701863f0c7ae804702c6006c01f8d17173a2d3c5d2802d1e3900fe5d18bad16ae2f047a982a7062900b63d0874a804b00e404480fb005a061c2d685970cce085c2f682ae80430224209800501821004273804101fe00942d680f51dd201bc03a8021007d009600280b50112104c0608401007a139c23c80ff008204e400380450b6201e43458025009e129408184650226328c00c80a7085a030c262862f0d62159c27a8fc300ba032c13e801b057e25dc16182c909b61e143d583290e9d009604480050826030420080ff00820084012803e809f02242d8806300fa017402740318112061c0208007082625e424884e7018200f405980ff006200844e8890d04ca0194054806c806300e400380890082124407d802d030e104c4bc84e7018200c42b380ab0152166c032809903f63572018c03d016617440d480f9039e01dc02d81fa805b13d4366402581ca0a7419e400581fe0104044841302c20094016805100ce001404880c700be00844bb803101ca25a2018c0890062012403483dd00ea01ba02fc067011200b404880ff00820094209805f18c625bc03b8c9500e5017e02080ff082600f4044807b0b5a017a063c08902c200b4033811507de33741518072812300f40598413000e02240c384f90cd619b427685ad0c2a16fc2fc842900f6115403b8c26800b03fc020808908260584012802d00a200f4059800700ce00e40df81c72086034c07c8005022a337415181d300e7022402a803189da16b401886c280ab0124166400580ce340404480250072001428c86cd0bde017c2768454800b022401285c509ea3304017805f024e04ac27685ad01ba027402a80b11f5e0afc0028b9480630224018862f08ea00ba002c4ed008a1b0c30c8437000a1b1402e80c680bf082c09c808900923ba410b806907ba017c49682bf077e329a01fc2bf003500e679680390012022c6098d2f1a020e6407680e9007e397c2208ee9082601a201fc03f011601cc681400581220012027c04f00090296052800480c7018c002403180620012074c0e9000904261478004805f00bc002410383fe0012067c0cf0009001e003800481eb03d40024101846e001207fccaf000903be806800481db258c00240e587ee0012070c1930009037e3da800481bb066c00240d99e42001206bc177000903367f480048197372c00240c99cb60012063cd0f000903066e28004816b3d0c00240b398220012058ce67000902be7348004815b2f4c00240ab99420012054c7b10009029e3db80048147334400240a18152001202ec05d0009027e059800480a7014c002409d8156001204dc0a7000902665f18004812f05cc002408f81460012045c0b1000902261e6800480d3085c473892100d223da039c0051cce3cb42fd8295005e123c1f480730a3a022423b80d1005102266978c1300e63df201cc39b007101fe0f5800480fb00141fb8d7b0d860cc4055407b800a073c6ae81a7051d01e606f800480ef001402e81df17c5012600282c7009202aa035c0050ac601aa03ac2c500ea1a64349869f146101d603a86970d3a294a03aca2d0d1e28ba01cc0050072014c059839d1cce1104042406d800a00bc1e6849b08aa061c71e842880d7287c017406584ca370202dc29f0542115202cc00509c2037202ac005006235c43188136804b0014176802480870e2467c402d800a016c0b780a68053001405880510052016401685ad20ae13840dc81e7001207e41a3804311fe3a9c02a80e51719015628185051709010e0f980eb163a34345b6402d80520164016816103ce00242d88005016206e4002806700a20d1c021905703e60a640758b771abe2db2021c00500a202c42728e6703f2011409c817711fa01940218be30022))) (q (q (ReplayFast.packedGroup 5 0x403381f90116003403f80052062006c7718007011210040018fb51596103c4e54003802a012c008800d0116001401d8093041640c400d8ee30006005c8328b76802f000c68c80e316890056008808b000a00ec049820b00062dbc0758f6480230e2c001400d811600142d5800101a1001e0068005802201bc002800316520e1c0158007165e140c0c280db0036033c58e4007800a000c5948387011a001c0b68b1c8023001459480030b5a2cc42d78d5f165d00160088005002e022c00a4017818a002c5d94015800a008400c80b90096000c1c3806706b2041409d8017003a005400081f916ea0d1c192805702be006a00ec005000600841c3804b003202e4082813b002e040c2a88003070e000c09d802b0a0631fc1b0820b0e8a1d0c04a84cd0dde057c2b88cc905ba006a00bc00300560d64000802316e601c466f823f0da6005c39f8c0d177500660018387008a00745478b55003207240608569072216c200ec0030056007c0818551002a00045ab8c7f168a082c7d2801c80332eec00c8b54804300445d480051756022c00f8b5108ca00bc2a88003005600545d68c0d0a061d143a184cd0dde15c409e8da4800b022c00280111752139c0028021017e16ac5d680db00022dba010c005000600445d4808900422a241a48045004a2eb42d88c0d01fa1cf47c58b50804b022400183590692035400b85ab16a238c45d74021800600ac1a484eb0b5a16bc05880bf175e2eb41c18c0d0aa63e1c39e8f63041639345a840198a360302002c3bb0096000c1c38d970da21d24756801900060e1c02583bb1b2e1b443a4837308321b4c37c8dbf0dae1c1c04580c509ce00140108025004e0e4406040279bda2d62012c08b094a0224001835900de16c402480170d8a058c0a2402180ce07e4045800306b216b42d5806f068e135c49d88fd0a060a6200cc04b00060e1c00880c500c204d47da40119f3e000a005c0270051000e01c808b00322e8c0088b9d00062e7c00580b500120e0c0258021001a00145b68337041d00860018b9f00160024082800d164d00660088b9d00062e7c00c8ba1001600242d785ab00de1d445d2401980062e7c00ac1910175004e06f80c88023000c5cf808b1d61000e00880130022006400a8163012e2d3c09f8021174a0ef400184b7005e154469040038032004400a8097169e00845d28be902c6398c001808b0e9202c41c18d1c8043004427085ab0262058c008801917d2025c5a78461099e2c9c04584790d1640c40784015811600646078be90112027410f80150b562e8c6a28b6d00422d3c09f80b7019e006a010c0270021005605180090032) (ReplayFast.packedGroup 3 0x22400b801f013603640578093001a3dc2013d005004d0066045821d003100b604580950082087200cc0070006007a009c089002e006c01280230032004c04d40118112005c00d80250046006408481df002100ae2738005004f006c01180b0801b099407b80f3035a00340dd8106801f00bc007859b0b610096044801700360282009c0110b9e0026009800880230044004400d801a0022011c39f001100860878008803f00cc004401d806a002200dc09f0011006601b8008802f014c0044015811e0292000c08b0001004e02980848023014c043400d80a6020a003c08b01250016045800380060e4c00940038116)) (q (ReplayFast.packedGroup 2 0x5c0668028800f008c010801d0011000e04480990136007c0578007002a003407081270201000604580890002305c0028017003e026c06c80af01263834006815f004d00060458089008a000c01680190002005c01280110046004c04d80d9015616b4584827902fe049c0074003811640c400580030116) (ReplayFast.packedGroup 0 0x1000a006c0034001800a005c00d800900060002004c02b0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23320 : (runProg 6 (evenMask 217) (s23320,get4 s23320 0) p23320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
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
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h52 h70 h80 h85 h88 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s23320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1057 21),Z5570,(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u108 Z2147 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z187,Z4476,Z187,Z187⟩,⟨(R u27 Z1396 27),(R (R Z6454 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2342,Z3258⟩,⟨⟨Z565,(R Z4794 u8 8),Z565,Z565⟩,⟨Z1545,(R (R Z7117 u24 24) u88 88),Z1545,Z1545⟩,(R u52 Z2552 52),Z3449⟩,⟨⟨(R Z774 u80 80),Z5091,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1817,Z7526,Z1817,Z1817⟩,(R u120 Z2790 120),Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1164 21),Z5716,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2195 u44 44),(R u57 Z3110 57)⟩,⟨⟨(R Z326 u5 5),Z4568,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1429 91),Z6680,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2380 u102 102),(R Z3285 u56 56)⟩,⟨⟨(R Z643 u5 5),(R Z4849 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1584 91),Z7209,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2592,Z3564⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5166,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1879 37),(R (R Z7647 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 Z2840 120),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4304,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,Z5778,Z1329,Z1329⟩,(R u108 Z2262 108),Z3174⟩,⟨⟨(R u65 Z450 65),Z4640,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R (R Z6820 u24 24) u88 88),Z1503,Z1503⟩,Z2424,(R u120 Z3310 120)⟩,⟨⟨Z677,(R Z4887 u8 8),Z677,Z677⟩,⟨(R Z1655 u80 80),Z7278,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u52 Z2655 52),Z3635⟩,⟨⟨Z920,Z5327,Z920,Z920⟩,⟨(R u37 Z1972 37),(R (R Z7685 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2934 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4395,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),(R (R Z6186 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2285 37),Z3203⟩,⟨⟨Z506,Z4728,Z506,Z506⟩,⟨Z1526,Z7048,Z1526,Z1526⟩,(R u108 (R u104 Z2466 104) 108),Z3385⟩,⟨⟨(R Z720 u80 80),Z5065,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1735 u38 38),Z7357,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2734 101),Z3708⟩,⟨⟨(R u91 Z970 91),Z5428,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u120 (R u104 Z2057 104) 120),(R u57 Z2951 57),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4144,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5578,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2155 108),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z191,Z4504,Z191,Z191⟩,⟨(R u27 Z1400 27),(R (R Z6460 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2353 u38 38),Z3263⟩,⟨⟨(R Z589 u44 44),(R Z4815 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1549,Z7134,Z1549,Z1549⟩,Z2560,Z3475⟩,⟨⟨(R u16 Z781 16),Z5122,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u52 Z1828 52),Z7554,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z2804 u102 102),Z3799⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5736,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2222,(R u121 Z3136 121)⟩,⟨⟨(R Z349 u69 69),Z4587,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1461 21),Z6755,(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2389,Z3293⟩,⟨⟨Z650,(R Z4856 u8 8),Z650,Z650⟩,⟨(R u91 Z1591 91),(R (R Z7229 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2600 52),Z3572⟩,⟨⟨(R u65 Z866 65),Z5175,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1885 37),(R (R Z7654 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 Z2887 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4324,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,Z5845,Z1350,Z1350⟩,(R u108 Z2266 108),Z3182⟩,⟨⟨Z475,Z4656,Z475,Z475⟩,⟨Z1507,(R (R Z6827 u24 24) u88 88),Z1507,Z1507⟩,Z2431,Z3325⟩,⟨⟨(R u16 Z684 16),(R Z4896 u8 8),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7314,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2662 52),Z3642⟩,⟨⟨Z930,Z5352,Z930,Z930⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7696,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2938 121),(R Z3976 u8 8)⟩⟩,⟨⟨⟨Z161,Z4412,Z161,Z161⟩,⟨(R u91 Z1383 91),Z6196,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2310 101),Z3207⟩,⟨⟨Z510,(R Z4761 u8 8),Z510,Z510⟩,⟨Z1531,Z7058,Z1531,Z1531⟩,(R u108 Z2473 108),Z3412⟩,⟨⟨(R u16 Z729 16),Z5072,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1761 u102 102),Z7389,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2753,Z3719⟩,⟨⟨(R u91 Z980 91),Z5441,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2096 121),(R u57 Z2955 57),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4164,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1104 21),Z5606,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u108 Z2159 108),Z3052⟩,⟨⟨(R (R u70 (R Z295 u69 69) 70) u102 102),Z4532,(R (R u70 (R Z295 u69 69) 70) u102 102),(R (R u70 (R Z295 u69 69) 70) u102 102)⟩,⟨(R u91 Z1421 91),(R (R Z6482 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2365,Z3268⟩,⟨⟨(R u108 Z607 108),(R Z4826 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1559 27),(R (R Z7176 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2584,Z3496⟩,⟨⟨(R u16 Z789 16),Z5146,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1848,(R (R Z7634 u24 24) u88 88),Z1848,Z1848⟩,(R Z2827 u56 56),Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4256,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5752,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u108 Z2253 108),(R u121 Z3143 121)⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z4600,(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R Z1494 u85 85),(R (R Z6767 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2404,(R u120 Z3299 120)⟩,⟨⟨(R Z666 u69 69),(R Z4863 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1598 91),(R (R Z7236 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2641 u116 116),Z3589⟩,⟨⟨Z898,Z5181,Z898,Z898⟩,⟨(R u101 Z1896 101),(R (R Z7659 u24 24) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120),Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4348,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,Z5854,Z1354,Z1354⟩,(R u108 Z2270 108),Z3192⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1512,Z6851,Z1512,Z1512⟩,Z2435,Z3351⟩,⟨⟨Z703,Z4905,Z703,Z703⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7334 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2700,Z3649⟩,⟨⟨Z934,Z5379,Z934,Z934⟩,⟨(R u101 Z1996 101),Z7834,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2942 121),(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z165,Z4436,Z165,Z165⟩,⟨(R u91 Z1388 91),(R (R Z6354 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2317 101),Z3211⟩,⟨⟨(R u27 Z531 27),(R Z4776 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1536,Z7092,Z1536,Z1536⟩,(R u57 Z2493 57),Z3418⟩,⟨⟨Z764,Z5080,Z764,Z764⟩,⟨Z1773,(R (R Z7506 u24 24) u88 88),Z1773,Z1773⟩,(R (R Z2774 u38 38) u56 56),Z3745⟩,⟨⟨(R u52 Z999 52),Z5472,(R u52 Z999 52),(R u52 Z999 52)⟩,Z2134,(R u121 Z2975 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1140 70),Z5671,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2170,(R u108 Z3097 108)⟩,⟨⟨Z300,Z4552,Z300,Z300⟩,⟨(R u91 Z1425 91),(R (R Z6490 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2374,Z3276⟩,⟨⟨Z621,(R Z4838 u8 8),Z621,Z621⟩,⟨(R u27 Z1570 27),Z7185,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2588 u116 116),Z3522⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5156,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z7641 u24 24) u88 88),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u120 Z2834 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4280,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5773,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2258 108),Z3155⟩,⟨⟨(R u1 Z411 1),Z4620,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1499 u85 85),(R (R Z6794 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2415,(R u120 Z3304 120)⟩,⟨⟨Z671,(R Z4882 u8 8),Z671,Z671⟩,⟨(R u16 Z1625 16),Z7248,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2646,Z3616⟩,⟨⟨Z909,Z5276,Z909,Z909⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z7677 u24 24) u88 88),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u121 Z2930 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4368,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1358,(R (R Z5983 u24 24) u88 88),Z1358,Z1358⟩,(R u108 Z2274 108),Z3198⟩,⟨⟨Z498,Z4700,Z498,Z498⟩,⟨Z1516,Z6882,Z1516,Z1516⟩,(R u16 Z2451 16),Z3357⟩,⟨⟨(R u70 Z714 70),Z4945,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1712,(R (R Z7341 u24 24) u88 88),Z1712,Z1712⟩,(R u37 (R u21 Z2716 21) 37),Z3665⟩,⟨⟨(R u27 Z945 27),Z5405,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2000 101),(R u57 Z2947 57),(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z177,Z4460,Z177,Z177⟩,⟨(R u91 Z1392 91),(R (R Z6450 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2329,Z3232⟩,⟨⟨(R u91 Z554 91),(R Z4789 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1541,(R (R Z7112 u24 24) u88 88),Z1541,Z1541⟩,(R u121 Z2529 121),Z3443⟩,⟨⟨Z770,Z5085,Z770,Z770⟩,⟨Z1811,(R (R Z7511 u24 24) u88 88),Z1811,Z1811⟩,(R (R Z2779 u38 38) u56 56),Z3750⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5548,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z2141 u44 44),(R u121 Z2979 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5571,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2148,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z188,Z4480,Z188,Z188⟩,⟨(R u27 Z1397 27),(R (R Z6455 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2348,Z3259⟩,⟨⟨(R u16 Z570 16),(R Z4796 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1546,Z7118,Z1546,Z1546⟩,(R u52 Z2553 52),Z3469⟩,⟨⟨(R Z775 u80 80),Z5108,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1818,Z7528,Z1818,Z1818⟩,(R u120 Z2792 120),Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,Z5732,Z1193,Z1193⟩,(R u108 Z2197 108),(R u57 Z3112 57)⟩,⟨⟨Z334,Z4572,Z334,Z334⟩,⟨(R u91 Z1430 91),(R (R Z6736 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2381 u102 102),(R Z3288 u56 56)⟩,⟨⟨Z645,(R Z4852 u8 8),Z645,Z645⟩,⟨(R u91 Z1585 91),Z7212,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2593 u116 116),Z3566⟩,⟨⟨Z830,Z5169,Z830,Z830⟩,⟨(R u37 Z1880 37),(R (R Z7649 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 Z2841 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4308,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,Z5780,Z1330,Z1330⟩,(R u108 Z2263 108),Z3175⟩,⟨⟨Z455,Z4644,Z455,Z455⟩,⟨Z1504,(R (R Z6823 u24 24) u88 88),Z1504,Z1504⟩,Z2427,Z3313⟩,⟨⟨Z678,(R Z4888 u8 8),Z678,Z678⟩,⟨(R (R Z1656 u80 80) u88 88),Z7282,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u52 Z2656 52),Z3637⟩,⟨⟨Z922,Z5334,Z922,Z922⟩,⟨(R u37 Z1973 37),(R (R Z7686 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2935 121),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4396,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),(R (R Z6188 u24 24) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2291 37),Z3204⟩,⟨⟨Z507,Z4732,Z507,Z507⟩,⟨Z1527,Z7050,Z1527,Z1527⟩,(R u108 Z2467 108),Z3386⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨(R Z1737 u38 38),Z7364,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2738 101),Z3713⟩,⟨⟨(R u91 Z971 91),Z5431,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u104 (R Z2059 u102 102) 104),(R u57 Z2952 57),(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4148,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,Z5587,Z1095,Z1095⟩,(R u108 Z2156 108),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z192,Z4516,Z192,Z192⟩,⟨(R u27 Z1401 27),(R (R Z6470 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2354 u38 38),Z3264⟩,⟨⟨(R u108 Z595 108),(R Z4819 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1552,Z7140,Z1552,Z1552⟩,Z2573,Z3488⟩,⟨⟨(R u16 Z783 16),Z5127,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u52 Z1834 52),Z7558,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2806,Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5737,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R u108 Z2250 108),(R u121 Z3137 121)⟩,⟨⟨(R Z350 u69 69),Z4588,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u21 Z1467 21),Z6758,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2392,Z3294⟩,⟨⟨Z651,(R Z4857 u8 8),Z651,Z651⟩,⟨(R u91 Z1592 91),(R (R Z7232 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2604 52),Z3574⟩,⟨⟨Z883,Z5176,Z883,Z883⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7655 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u120 (R u104 Z2888 104) 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1351,Z5850,Z1351,Z1351⟩,(R u108 Z2267 108),Z3183⟩,⟨⟨Z478,Z4664,Z478,Z478⟩,⟨Z1508,(R (R Z6828 u24 24) u88 88),Z1508,Z1508⟩,Z2432,Z3326⟩,⟨⟨(R u16 Z687 16),(R Z4901 u8 8),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7317,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u52 Z2663 52),Z3644⟩,⟨⟨Z931,Z5358,Z931,Z931⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7756,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2939 121),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4424,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2311 101),Z3208⟩,⟨⟨Z511,(R Z4768 u8 8),Z511,Z511⟩,⟨Z1533,Z7063,Z1533,Z1533⟩,(R u104 Z2475 104),Z3413⟩,⟨⟨(R u16 Z733 16),Z5077,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1762,(R (R Z7501 u24 24) u88 88),Z1762,Z1762⟩,Z2760,Z3722⟩,⟨⟨(R u91 Z982 91),Z5443,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2112,(R u57 Z2956 57),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4168,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z5616,Z1113,Z1113⟩,Z2160,(R Z3075 u44 44)⟩,⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),Z4536,(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨(R u91 Z1422 91),(R (R Z6486 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2367,Z3270⟩,⟨⟨(R u108 Z611 108),(R Z4827 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1560 27),Z7177,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2585,Z3517⟩,⟨⟨(R u16 Z790 16),Z5151,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z7637 u24 24) u88 88),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R Z2829 u56 56),Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4264,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5760,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2255 108),(R u121 Z3144 121)⟩,⟨⟨(R u104 Z386 104),Z4604,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1495 u85 85),Z6768,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2406,Z3300⟩,⟨⟨(R Z668 u69 69),(R Z4865 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1606,(R (R Z7237 u24 24) u88 88),Z1606,Z1606⟩,(R Z2642 u116 116),Z3593⟩,⟨⟨Z901,Z5184,Z901,Z901⟩,⟨(R u101 Z1898 101),(R (R Z7673 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2915 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4352,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z5872,Z1355,Z1355⟩,(R u108 Z2271 108),Z3193⟩,⟨⟨Z485,Z4684,Z485,Z485⟩,⟨Z1513,Z6854,Z1513,Z1513⟩,Z2438,Z3352⟩,⟨⟨(R u70 Z705 70),Z4910,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7337 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2703 37),Z3651⟩,⟨⟨Z935,Z5381,Z935,Z935⟩,(R u101 Z1997 101),(R u121 Z2943 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z172,Z4444,Z172,Z172⟩,⟨(R u91 Z1389 91),Z6364,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u101 Z2320 101),Z3214⟩,⟨⟨(R u91 Z544 91),(R Z4777 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1537,(R (R Z7107 u24 24) u88 88),Z1537,Z1537⟩,(R u121 Z2516 121),Z3432⟩,⟨⟨Z765,Z5081,Z765,Z765⟩,⟨Z1787,(R (R Z7507 u24 24) u88 88),Z1787,Z1787⟩,(R (R Z2776 u38 38) u56 56),Z3746⟩,⟨⟨(R u52 Z1005 52),Z5492,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2135,(R u121 Z2976 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1141 70),Z5691,(R u70 Z1141 70),(R u70 Z1141 70)⟩,Z2188,(R Z3100 u116 116)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4556,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1426 91),(R (R Z6491 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2376 u102 102),Z3277⟩,⟨⟨(R Z639 u5 5),(R Z4842 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1571 27),Z7187,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2589 u116 116),Z3524⟩,⟨⟨(R u16 Z800 16),Z5159,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u104 Z1857 104),(R (R Z7642 u24 24) u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u120 Z2836 120),Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4288,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1307,Z5774,Z1307,Z1307⟩,(R u108 Z2259 108),Z3158⟩,⟨⟨(R u1 Z424 1),Z4624,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,Z6803,Z1500,Z1500⟩,Z2418,(R u120 Z3305 120)⟩,⟨⟨(R u16 Z672 16),(R Z4883 u8 8),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R Z1628 u24 24),Z7251,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u52 Z2649 52),Z3619⟩,⟨⟨Z910,Z5292,Z910,Z910⟩,⟨(R u37 Z1969 37),(R (R Z7679 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4372,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1365 27),Z5988,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2275 108),Z3200⟩,⟨⟨Z499,Z4704,Z499,Z499⟩,⟨Z1517,(R (R Z7041 u24 24) u88 88),Z1517,Z1517⟩,(R (R Z2456 u40 40) u44 44),Z3359⟩,⟨⟨(R u70 Z715 70),Z5005,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1726,(R (R Z7342 u24 24) u88 88),Z1726,Z1726⟩,(R u37 (R u21 Z2719 21) 37),Z3666⟩,⟨⟨(R u27 Z954 27),Z5409,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u120 (R u104 Z2047 104) 120),(R u57 Z2948 57),(R Z4012 u8 8)⟩⟩,⟨⟨⟨Z184,Z4464,Z184,Z184⟩,⟨(R u91 Z1393 91),(R (R Z6451 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2332,Z3233⟩,⟨⟨(R u91 Z555 91),(R Z4790 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1542,(R (R Z7113 u24 24) u88 88),Z1542,Z1542⟩,Z2537,Z3445⟩,⟨⟨(R Z771 u80 80),Z5086,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1812,Z7512,Z1812,Z1812⟩,(R u120 Z2780 120),Z3752⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5550,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R Z2143 u44 44),(R u121 Z2980 121),Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5572,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2152,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z189,Z4488,Z189,Z189⟩,⟨(R u27 Z1398 27),(R (R Z6456 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2350 u38 38),Z3260⟩,⟨⟨(R u16 Z576 16),(R Z4797 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1547,Z7119,Z1547,Z1547⟩,(R u52 Z2554 52),Z3470⟩,⟨⟨(R u16 Z778 16),Z5115,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u52 Z1821 52),Z7530,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u120 Z2794 120),Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4227,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5733,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,(R u108 Z2198 108),(R u57 Z3118 57)⟩,⟨⟨Z343,Z4580,Z343,Z343⟩,⟨Z1446,(R (R Z6752 u24 24) u88 88),Z1446,Z1446⟩,Z2382,Z3291⟩,⟨⟨Z647,(R Z4853 u8 8),Z647,Z647⟩,⟨(R u91 Z1586 91),(R (R Z7227 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2594,Z3569⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5171,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1882 37),(R (R Z7650 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2843,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1331,Z5782,Z1331,Z1331⟩,(R u108 Z2264 108),Z3178⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1505,(R (R Z6824 u24 24) u88 88),Z1505,Z1505⟩,Z2429,Z3319⟩,⟨⟨Z681,(R Z4892 u8 8),Z681,Z681⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7308 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u52 Z2657 52),Z3639⟩,⟨⟨Z924,Z5335,Z924,Z924⟩,⟨(R u37 Z1974 37),(R (R Z7687 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2936 121),Z3887⟩⟩,⟨⟨⟨Z139,Z4400,Z139,Z139⟩,⟨(R u91 Z1381 91),Z6192,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2304 101),Z3205⟩,⟨⟨Z508,(R Z4735 u8 8),Z508,Z508⟩,⟨Z1528,Z7052,Z1528,Z1528⟩,(R u104 Z2469 104),Z3388⟩,⟨⟨(R u16 Z726 16),Z5067,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1759 u102 102),Z7383,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u101 Z2740 101),Z3716⟩,⟨⟨(R u91 Z973 91),Z5432,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u57 Z2067 57),(R u57 Z2953 57),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4152,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1100 21),Z5596,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u108 Z2157 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z193,Z4520,Z193,Z193⟩,⟨(R u27 Z1403 27),(R (R Z6472 u24 24) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2355 u38 38),Z3265⟩,⟨⟨(R u108 Z600 108),(R Z4823 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1554 27),Z7164,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2574,Z3489⟩,⟨⟨(R u16 Z784 16),Z5136,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u104 Z1845 104),Z7565,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2817,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1199 u88 88),Z5750,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u108 Z2251 108),(R u121 Z3138 121)⟩,⟨⟨(R Z352 u69 69),Z4592,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1470,Z6761,Z1470,Z1470⟩,Z2395,(R u120 Z3295 120)⟩,⟨⟨Z654,(R Z4858 u8 8),Z654,Z654⟩,⟨(R u91 Z1596 91),(R (R Z7233 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2632,Z3575⟩,⟨⟨Z894,Z5177,Z894,Z894⟩,⟨(R u101 Z1894 101),(R (R Z7657 u24 24) u88 88),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u120 (R u104 Z2893 104) 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4332,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1352,Z5851,Z1352,Z1352⟩,(R u108 Z2268 108),Z3184⟩,⟨⟨Z480,Z4668,Z480,Z480⟩,⟨Z1509,Z6833,Z1509,Z1509⟩,Z2433,Z3339⟩,⟨⟨Z690,(R Z4902 u8 8),Z690,Z690⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7332 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u52 Z2667 52),Z3645⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7767,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2940 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4428,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1385 91),(R (R Z6248 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2313 101),Z3209⟩,⟨⟨(R u27 Z518 27),(R Z4773 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1534,(R (R Z7083 u24 24) u88 88),Z1534,Z1534⟩,(R u108 (R u104 Z2478 104) 108),Z3415⟩,⟨⟨Z739,Z5078,Z739,Z739⟩,⟨(R Z1763 u102 102),(R (R Z7502 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2762,Z3742⟩,⟨⟨Z985,Z5452,Z985,Z985⟩,Z2117,(R u121 Z2973 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4180,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1138 70),Z5653,(R u70 Z1138 70),(R u70 Z1138 70)⟩,Z2161,(R u108 Z3090 108)⟩,⟨⟨(R (R u70 (R Z297 u69 69) 70) u102 102),Z4544,(R (R u70 (R Z297 u69 69) 70) u102 102),(R (R u70 (R Z297 u69 69) 70) u102 102)⟩,⟨(R u91 Z1423 91),(R (R Z6488 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2368,Z3271⟩,⟨⟨(R Z612 u80 80),(R Z4833 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1565 27),Z7178,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2586,Z3519⟩,⟨⟨(R u16 Z793 16),Z5152,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u104 Z1851 104),(R (R Z7638 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2830 u56 56),Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4272,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5767,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2256 108),(R u121 Z3149 121)⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z4612,(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨Z1496,Z6773,Z1496,Z1496⟩,Z2407,(R u120 Z3301 120)⟩,⟨⟨(R Z669 u69 69),(R Z4867 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u16 Z1618 16),Z7238,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R Z2644 u116 116),Z3604⟩,⟨⟨Z906,Z5190,Z906,Z906⟩,⟨(R u101 Z1899 101),(R (R Z7675 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2924 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4360,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R (R Z5981 u24 24) u88 88),Z1356,Z1356⟩,(R u108 Z2272 108),Z3194⟩,⟨⟨Z488,Z4688,Z488,Z488⟩,⟨Z1514,Z6869,Z1514,Z1514⟩,(R u16 Z2439 16),Z3353⟩,⟨⟨(R u70 Z706 70),Z4914,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7338 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2708 37),Z3661⟩,⟨⟨Z936,Z5401,Z936,Z936⟩,(R u101 Z1998 101),(R u121 Z2945 121),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z173,Z4448,Z173,Z173⟩,⟨(R u91 Z1390 91),Z6390,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u101 Z2322 101),Z3219⟩,⟨⟨(R u91 Z548 91),(R Z4783 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1538,(R (R Z7108 u24 24) u88 88),Z1538,Z1538⟩,(R u121 Z2519 121),Z3433⟩,⟨⟨Z766,Z5082,Z766,Z766⟩,⟨Z1788,(R (R Z7509 u24 24) u88 88),Z1788,Z1788⟩,(R (R Z2777 u38 38) u56 56),Z3747⟩,⟨⟨(R u52 Z1009 52),Z5545,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R Z2138 u44 44),(R u121 Z2977 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4212,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5710,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R Z2193 u44 44),Z3105⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4560,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),(R (R Z6492 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2377 u102 102),Z3280⟩,⟨⟨(R Z640 u5 5),(R Z4846 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1572 27),(R (R Z7203 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2590 u116 116),Z3525⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5162,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u108 Z1859 108),(R (R Z7643 u24 24) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u120 Z2837 120),Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4292,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1319,Z5776,Z1319,Z1319⟩,(R u108 Z2260 108),Z3172⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1501,(R (R Z6818 u24 24) u88 88),Z1501,Z1501⟩,Z2420,(R u120 Z3307 120)⟩,⟨⟨(R u16 Z674 16),(R Z4884 u8 8),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7254,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u52 Z2650 52),Z3632⟩,⟨⟨Z914,Z5297,Z914,Z914⟩,⟨(R u37 Z1970 37),(R (R Z7680 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4384,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1377 27),(R (R Z6122 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2276,Z3201⟩,⟨⟨Z501,Z4708,Z501,Z501⟩,⟨Z1518,Z7042,Z1518,Z1518⟩,(R u108 Z2462 108),Z3382⟩,⟨⟨Z716,Z5020,Z716,Z716⟩,⟨(R Z1733 u38 38),Z7343,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u101 Z2729 101),Z3668⟩,⟨⟨(R u91 Z964 91),Z5421,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u120 (R u104 Z2054 104) 120),(R u57 Z2949 57),(R Z4016 u8 8)⟩⟩,⟨⟨⟨Z185,Z4468,Z185,Z185⟩,⟨Z1394,(R (R Z6452 u24 24) u88 88),Z1394,Z1394⟩,Z2335,Z3234⟩,⟨⟨(R u91 Z557 91),(R Z4792 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1543,(R (R Z7115 u24 24) u88 88),Z1543,Z1543⟩,Z2541,Z3446⟩,⟨⟨(R Z772 u80 80),Z5089,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1813,Z7513,Z1813,Z1813⟩,(R u120 Z2781 120),Z3754⟩,⟨⟨(R (R Z1041 u88 88) u116 116),Z5567,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R u108 Z2144 108),(R u121 Z2981 121),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4140,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5574,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2154 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z190,Z4492,Z190,Z190⟩,⟨(R u27 Z1399 27),(R (R Z6458 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2351 u38 38),Z3262⟩,⟨⟨(R u16 Z582 16),(R Z4798 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1548,Z7132,Z1548,Z1548⟩,(R u52 Z2557 52),Z3472⟩,⟨⟨(R u16 Z780 16),Z5116,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1822,Z7536,Z1822,Z1822⟩,Z2797,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4228,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5735,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u108 Z2201 108),(R u121 Z3132 121)⟩,⟨⟨(R Z348 u69 69),Z4584,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u21 Z1455 21),Z6754,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2388,(R u120 Z3292 120)⟩,⟨⟨Z648,(R Z4854 u8 8),Z648,Z648⟩,⟨(R u91 Z1590 91),(R (R Z7228 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2597 52),Z3570⟩,⟨⟨(R u65 Z859 65),Z5172,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1883 37),(R (R Z7651 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2858,Z3858⟩⟩,⟨⟨⟨Z88,Z4320,Z88,Z88⟩,⟨Z1347,Z5788,Z1347,Z1347⟩,(R u108 Z2265 108),Z3181⟩,⟨⟨Z471,Z4652,Z471,Z471⟩,⟨Z1506,(R (R Z6826 u24 24) u88 88),Z1506,Z1506⟩,Z2430,Z3321⟩,⟨⟨(R u16 Z683 16),(R Z4895 u8 8),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7310,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u52 Z2661 52),Z3641⟩,⟨⟨Z927,Z5341,Z927,Z927⟩,⟨(R u104 (R u101 Z1985 101) 104),Z7691,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2937 121),Z3888⟩⟩,⟨⟨⟨Z141,Z4404,Z141,Z141⟩,⟨(R u91 Z1382 91),Z6194,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2307 101),Z3206⟩,⟨⟨Z509,(R Z4740 u8 8),Z509,Z509⟩,⟨Z1529,(R (R Z7056 u24 24) u88 88),Z1529,Z1529⟩,(R u108 (R u104 Z2472 104) 108),Z3390⟩,⟨⟨(R u16 Z728 16),Z5070,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1760 u102 102),Z7387,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2748 u85 85),Z3718⟩,⟨⟨(R u91 Z977 91),Z5438,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2093 121),(R u57 Z2954 57),(R Z4040 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4156,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1102 21),Z5603,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 Z2158 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u70 Z287 70),Z4528,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u27 Z1404 27),(R (R Z6476 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2356,Z3267⟩,⟨⟨(R u108 Z606 108),(R Z4825 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1558 27),Z7166,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2577,Z3495⟩,⟨⟨(R u16 Z787 16),Z5141,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u108 Z1846 108),(R (R Z7633 u24 24) u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2824,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5751,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2252 108),(R u121 Z3142 121)⟩,⟨⟨(R u70 Z380 70),Z4596,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1483,Z6763,Z1483,Z1483⟩,Z2401,(R u120 Z3298 120)⟩,⟨⟨(R Z665 u69 69),(R Z4862 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1597 91),(R (R Z7235 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2636,Z3578⟩,⟨⟨Z896,Z5180,Z896,Z896⟩,⟨(R u101 Z1895 101),(R (R Z7658 u24 24) u88 88),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u120 (R u104 Z2899 104) 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4344,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1353,Z5852,Z1353,Z1353⟩,(R u108 Z2269 108),Z3187⟩,⟨⟨Z481,Z4672,Z481,Z481⟩,⟨Z1511,Z6850,Z1511,Z1511⟩,Z2434,Z3341⟩,⟨⟨(R u70 Z702 70),(R Z4903 u8 8),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7333 u24 24) u88 88),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R u52 Z2670 52) u56 56),Z3647⟩,⟨⟨Z933,Z5377,Z933,Z933⟩,⟨(R u101 Z1995 101),Z7795,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2941 121),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4432,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1387 91),Z6254,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2316 101),Z3210⟩,⟨⟨(R u27 Z522 27),(R Z4774 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1535,Z7085,Z1535,Z1535⟩,(R u57 Z2490 57),Z3417⟩,⟨⟨Z761,Z5079,Z761,Z761⟩,⟨Z1765,(R (R Z7503 u24 24) u88 88),Z1765,Z1765⟩,Z2771,Z3743⟩,⟨⟨Z989,Z5462,Z989,Z989⟩,Z2122,(R u121 Z2974 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z5661,Z1139,Z1139⟩,Z2168,(R u108 Z3094 108)⟩,⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4548,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u91 Z1424 91),(R (R Z6489 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2371,Z3274⟩,⟨⟨Z618,(R Z4836 u8 8),Z618,Z618⟩,⟨(R u27 Z1566 27),Z7183,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2587,Z3521⟩,⟨⟨(R u16 Z796 16),Z5154,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u108 Z1853 108),(R (R Z7640 u24 24) u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u120 Z2833 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5772,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2257 108),(R u121 Z3150 121)⟩,⟨⟨Z406,Z4616,Z406,Z406⟩,⟨(R Z1498 u85 85),Z6776,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2412,Z3303⟩,⟨⟨(R Z670 u69 69),(R Z4876 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u16 Z1622 16),Z7242,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R Z2645 u116 116),Z3613⟩,⟨⟨Z908,Z5202,Z908,Z908⟩,⟨(R u101 Z1901 101),(R (R Z7676 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2929 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1357,(R (R Z5982 u24 24) u88 88),Z1357,Z1357⟩,(R u108 Z2273 108),Z3196⟩,⟨⟨Z497,Z4692,Z497,Z497⟩,⟨Z1515,Z6875,Z1515,Z1515⟩,(R u16 Z2445 16),Z3355⟩,⟨⟨Z707,Z4937,Z707,Z707⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7340 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3663⟩,⟨⟨(R u27 Z941 27),Z5403,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1999 101),Z2946,(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z176,Z4452,Z176,Z176⟩,⟨(R u91 Z1391 91),(R (R Z6449 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2325,Z3221⟩,⟨⟨(R u91 Z550 91),(R Z4788 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1540,(R (R Z7109 u24 24) u88 88),Z1540,Z1540⟩,(R u121 Z2525 121),Z3441⟩,⟨⟨Z768,Z5083,Z768,Z768⟩,⟨Z1791,(R (R Z7510 u24 24) u88 88),Z1791,Z1791⟩,(R Z2778 u38 38),Z3749⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5546,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z2140 u44 44),(R u121 Z2978 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4216,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5715,Z1148,Z1148⟩,(R Z2194 u44 44),(R u57 Z3106 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4564,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),Z6678,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2379 u102 102),Z3283⟩,⟨⟨(R Z642 u5 5),(R Z4847 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1580 91),Z7205,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2591 u116 116),Z3563⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5165,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z7646 u24 24) u88 88),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u120 Z2839 120),Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4296,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1324,Z5777,Z1324,Z1324⟩,(R u108 Z2261 108),Z3173⟩,⟨⟨(R u65 Z441 65),Z4632,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1502,(R (R Z6819 u24 24) u88 88),Z1502,Z1502⟩,Z2421,(R u120 Z3308 120)⟩,⟨⟨(R u16 Z675 16),(R Z4886 u8 8),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1654 u88 88),Z7259,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u52 Z2651 52),Z3633⟩,⟨⟨Z916,Z5314,Z916,Z916⟩,⟨(R u37 Z1971 37),(R (R Z7681 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2933 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1378 91),(R (R Z6124 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2278 37),Z3202⟩,⟨⟨Z504,Z4724,Z504,Z504⟩,⟨Z1519,Z7044,Z1519,Z1519⟩,(R u104 Z2463 104),Z3384⟩,⟨⟨(R u70 Z717 70),Z5057,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1734 u38 38),Z7356,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u101 Z2732 101),Z3670⟩,⟨⟨(R u91 Z967 91),Z5426,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u120 (R u104 Z2056 104) 120),(R u57 Z2950 57),(R Z4020 u8 8)⟩⟩,⟨⟨⟨Z186,Z4472,Z186,Z186⟩,⟨(R u27 Z1395 27),(R (R Z6453 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2341,Z3237⟩,⟨⟨(R u91 Z558 91),(R Z4793 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1544,(R (R Z7116 u24 24) u88 88),Z1544,Z1544⟩,(R u52 Z2544 52),Z3447⟩,⟨⟨(R Z773 u80 80),Z5090,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1814,Z7525,Z1814,Z1814⟩,Z2788,Z3755⟩,⟨⟨(R u21 Z1044 21),Z5569,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 Z2145 108),(R u121 Z2982 121),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23320 ok23320)
