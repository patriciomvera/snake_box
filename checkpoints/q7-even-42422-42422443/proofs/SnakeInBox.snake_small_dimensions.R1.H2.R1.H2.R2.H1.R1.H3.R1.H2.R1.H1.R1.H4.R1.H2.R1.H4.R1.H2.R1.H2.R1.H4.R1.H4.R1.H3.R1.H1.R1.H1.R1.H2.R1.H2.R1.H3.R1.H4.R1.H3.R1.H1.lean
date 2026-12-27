import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s28490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 123705863938201) (lf 6862900447727854010392) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925325) (lf 7231817306008113594376) (lf 1925325) (lf 1925325)) (lf 16040943843)) (node (node (lf 110512261177481) (lf 878294296514854936) (lf 110512261177481) (lf 110512261177481)) (node (lf 3959791651) (lf 6420241649148895789096) (lf 3959791651) (lf 3959791651)) (node (lf 7852433477) (lf 8781370833098833657870) (lf 7852433477) (lf 7852433477)) (lf 8121131109)) (node (node (lf 86321931657349) (lf 1080971124496269356) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564857) (lf 882803942382665736) (lf 1564857) (lf 1564857)) (node (lf 6510256157) (lf 1062971567783002132) (lf 6510256157) (lf 6510256157)) (lf 1148555360443547838)) (node (node (lf 981886983952621714) (lf 1026938375871692886) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953567416) (lf 13289021510) (lf 12953567416) (lf 12953567416)) (node (lf 15906676963) (lf 8191237164420267802660) (lf 15906676963) (lf 15906676963)) (lf 3211553))) (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 9298194924635115274264) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 7305649318299359805448) (lf 6376005711) (lf 6376005711)) (lf 62129856897071)) (node (node (lf 1171471) (lf 878294296783290396) (lf 1171471) (lf 1171471)) (node (lf 909359) (lf 8486313017503677579310) (lf 909359) (lf 909359)) (node (lf 14967038163) (lf 1062957273728974862) (lf 14967038163) (lf 14967038163)) (lf 16443547861)) (node (node (lf 10268893319) (lf 1144021519413788718) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 129754385727502) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664186958) (lf 8191237158922709663770) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 1144039662764933220) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953940565910645915652) (lf 15972884590) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 6862999529118679597084) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040845519) (lf 7674737322161552801800) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710)) (node (node (lf 10805715087) (lf 878307491057238046) (lf 10805715087) (lf 10805715087)) (node (lf 7583834159) (lf 8486529196882861523002) (lf 7583834159) (lf 7583834159)) (node (lf 15101239449) (lf 8191048004439824875540) (lf 15101239449) (lf 15101239449)) (lf 2056315)) (node (node (lf 10330428896601853558792) (lf 1080971125435793466) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341787) (lf 129754385776660) (lf 4228341787) (lf 4228341787)) (node (lf 9371950412022486253726) (lf 108862389141536) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3383707)) (node (node (lf 122608365592719) (lf 756691608480841758) (lf 122608365592719) (lf 122608365592719)) (node (lf 44535120453701) (lf 129755660206131) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999717) (lf 130856782774366) (lf 16711999717) (lf 16711999717)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 107213659177000) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9298194926834138529820) (lf 1384489) (lf 1384489)) (node (lf 8855378520966094717072) (lf 7231790287708884205582) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 958547)) (node (node (lf 10134659219) (lf 963877533915988008) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 9150621006130030886998) (lf 1466531) (lf 1466531)) (node (lf 745555) (lf 107762072190996) (lf 745555) (lf 745555)) (lf 8658067573)) (node (node (lf 12416458905) (lf 1008916280780783688) (lf 12416458905) (lf 12416458905)) (node (lf 12953575599) (lf 87969520574496) (lf 12953575599) (lf 12953575599)) (node (lf 123709957996704) (lf 1062963872006799392) (lf 123709957996704) (lf 123709957996704)) (lf 3326229)) (node (node (lf 10625756950164884652056) (lf 1144019868133081152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1646789) (lf 7231763262812585050120) (lf 1646789) (lf 1646789)) (node (lf 16711753897) (lf 936857582734803014) (lf 16711753897) (lf 16711753897)) (lf 3293515)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 106113677861009) (lf 6641584554839210524696) (lf 106113677861009) (lf 106113677861009)) (node (lf 1794243) (lf 8781343808202534502408) (lf 1794243) (lf 1794243)) (lf 139104396091565)) (node (node (lf 7379454317793297612932) (lf 878307490654584856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966160048162) (lf 8264925063722461151272) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14295916741) (lf 8191093037137563779086) (lf 14295916741) (lf 14295916741)) (lf 8389566549)) (node (node (lf 6641530511650192507012) (lf 878300895061114926) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 936847137911209992) (lf 1466535) (lf 1466535)) (node (lf 1567305452923551772) (lf 129752305238036) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023841393)) (node (node (lf 1946378261) (lf 1144031966183538774) (lf 1946378261) (lf 1946378261)) (node (lf 12953518240) (lf 13959618640) (lf 12953518240) (lf 12953518240)) (node (lf 125909316706469) (lf 8191246171619522560036) (lf 125909316706469) (lf 125909316706469)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 8264852999531353325596) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731143) (lf 107761266884616) (lf 7449731143) (lf 7449731143)) (lf 69826438291503)) (node (node (lf 1216014783430770703) (lf 900827138327379996) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7449468943) (lf 8412580084404233699374) (lf 7449468943) (lf 7449468943)) (node (lf 15101255893) (lf 891790800135438350) (lf 15101255893) (lf 15101255893)) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 1008913530995081268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 738671706172063764) (lf 8120639529) (lf 8120639529)) (node (lf 123710025195735) (lf 1062963871604146202) (lf 123710025195735) (lf 123710025195735)) (lf 70926621089857)) (node (node (lf 86441664369572614550765582) (lf 1144040762276560998) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 1048695) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 130855037943876) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 3539321) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 9150395794262824747036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716473473078771784) (lf 891787501600555016) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 9372022478413690945710)) (node (node (lf 114909770817679) (lf 1026927928028200990) (lf 114909770817679) (lf 114909770817679)) (node (lf 7583834153) (lf 8265042170506912530496) (lf 7583834153) (lf 7583834153)) (node (lf 16711950537) (lf 87970862596116) (lf 16711950537) (lf 16711950537)) (lf 8523833435)) (node (node (lf 10268893333) (lf 900827140743299136) (lf 10268893333) (lf 10268893333)) (node (lf 137451705688242) (lf 12013748250) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510338081) (lf 130852622024736) (lf 6510338081) (lf 6510338081)) (lf 3260681)) (node (node (lf 8191210140627843104910) (lf 864783497096069160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512069) (lf 1071965574978715718) (lf 13490512069) (lf 13490512069)) (node (lf 16175128745) (lf 15972958318) (lf 16175128745) (lf 16175128745)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 107215269789760) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 6862972508620426952734) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 6051225688587089690638) (lf 1728595) (lf 1728595)) (lf 2056437)) (node (node (lf 1220629) (lf 1080971124227833896) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 9372063005305799114848) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6107586587) (lf 15838904340) (lf 6107586587) (lf 6107586587)) (lf 16980590836)) (node (node (lf 32437673631771) (lf 1117002671837872200) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 882803944261713956) (lf 12819325087) (lf 12819325087)) (node (lf 6913024035) (lf 1071986464424575008) (lf 6913024035) (lf 6913024035)) (lf 3490073)) (node (node (lf 88521357631641) (lf 1008922874427998292) (lf 88521357631641) (lf 88521357631641)) (node (lf 14027399305) (lf 5682263782215928414216) (lf 14027399305) (lf 14027399305)) (node (lf 1117019166727536808) (lf 1071986466974711878) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 9150395792063801491480) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14027432133) (lf 7305631303900850290696) (lf 14027432133) (lf 14027432133)) (lf 9298240007368016167084)) (node (node (lf 11611021445) (lf 1008913529116033048) (lf 11611021445) (lf 11611021445)) (node (lf 1417261) (lf 8265006128515753967656) (lf 1417261) (lf 1417261)) (node (lf 16443416725) (lf 107761669537806) (lf 16443416725) (lf 16443416725)) (lf 7852433461)) (node (node (lf 7822230220957683957892) (lf 954870335063883822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 135805524836360) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 107762474844186) (lf 1826911) (lf 1826911)) (lf 70927023808609)) (node (node (lf 10805813397) (lf 1080987068958376032) (lf 10805813397) (lf 10805813397)) (node (lf 1614019) (lf 14899142750) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8191291207615796346916) (lf 16443547845) (lf 16443547845)) (lf 3457321))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 6346436651858344083484) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731087) (lf 15838806024) (lf 7449731087) (lf 7449731087)) (lf 110621361578709332299202606)) (node (node (lf 113809185431687) (lf 1035935127148740636) (lf 113809185431687) (lf 113809185431687)) (node (lf 130854635823270) (lf 8855446057362144362542) (lf 130854635823270) (lf 130854635823270)) (node (lf 15101255881) (lf 1062971567380348942) (lf 15101255881) (lf 15101255881)) (lf 2089207)) (node (node (lf 18143619768329) (lf 1116999922052169780) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 12013699092) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 90170691190816) (lf 140202699612375) (lf 140202699612375)) (lf 3195139)) (node (node (lf 105014166282383) (lf 1135043458626453624) (lf 105014166282383) (lf 105014166282383)) (node (lf 98531217785703672605851654) (lf 999906881429028932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 15839313990) (lf 15504007367) (lf 15504007367)) (lf 3408183))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 1513271053890756680) (lf 1062971566977695752) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 7584211025)) (node (node (lf 114909770817673) (lf 1144021518340046878) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369155863667130408) (lf 9371954901322555981888) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1117015867253227720) (lf 720657312829931540) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16980599003)) (node (node (lf 88520954912905) (lf 1026927930309902400) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592315) (lf 12013797408) (lf 4362592315) (lf 4362592315)) (node (lf 8657838161) (lf 8191237162221244547104) (lf 8657838161) (lf 8657838161)) (lf 3244303)) (node (node (lf 35736342749213) (lf 864786795630952494) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027399367) (lf 129756331696208) (lf 14027399367) (lf 14027399367)) (node (lf 16175112393) (lf 1062971571004227652) (lf 16175112393) (lf 16175112393)) (lf 3342661))) (node (node (node (lf 9740205143286557491204) (lf 123158389719136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766245) (lf 9297969747952281223198) (lf 11342766245) (lf 11342766245)) (node (lf 14430150867) (lf 1062934183984447502) (lf 14430150867) (lf 14430150867)) (lf 2056439)) (node (node (lf 46731190542357) (lf 878297596391964716) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 9372081028500401651824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070875) (lf 1062957274131628052) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 10404369013426366930962) (lf 1008922877850550356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325151) (lf 129754385907748) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 108862657576996) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 88521357598865) (lf 1117024658647875696) (lf 88521357598865) (lf 88521357598865)) (node (lf 745551) (lf 7231790284410349322248) (lf 745551) (lf 745551)) (node (lf 7449960547) (lf 1071986467645800528) (lf 7449960547) (lf 7449960547)) (lf 3227987)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 8265006124671490523280) (lf 7822284261949826400280) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1679557) (lf 8781370829800298774536) (lf 1679557) (lf 1679557)) (lf 9298240007367613317292)) (node (node (lf 112160656195716) (lf 1116999920173121560) (lf 112160656195716) (lf 112160656195716)) (node (lf 1433647) (lf 7379481350381815316524) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 15838855182) (lf 52232641372183) (lf 52232641372183)) (lf 16712114357)) (node (node (lf 5838659603) (lf 1035935128356700206) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 806232303759261710) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 15838953498) (lf 53332690001951) (lf 53332690001951)) (lf 70927023611969)) (node (node (lf 52229017165851) (lf 1035953271707844708) (lf 52229017165851) (lf 52229017165851)) (node (lf 1613893) (lf 1933431) (lf 1613893) (lf 1613893)) (node (lf 134706081079461) (lf 8781650068370359042084) (lf 134706081079461) (lf 134706081079461)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 9150341751067296202780) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027448463) (lf 8191237149027105013768) (lf 14027448463) (lf 14027448463)) (lf 140203907735759)) (node (node (lf 927837190414786694) (lf 1144021518205829148) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3154485289) (lf 9297996781644673400884) (lf 3154485289) (lf 3154485289)) (node (lf 14430052505) (lf 1071934785230585870) (lf 14430052505) (lf 14430052505)) (lf 13872528070710259515448)) (node (node (lf 31338296188937) (lf 900827140340645946) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711688377) (lf 891811142442729492) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 1062939682750627872) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326211)) (node (node (lf 105014032031887) (lf 1080947483117223960) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 135805525327940) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 15839395920) (lf 131407143526599) (lf 131407143526599)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 15503532199) (lf 9298113862040845713436) (lf 15503532199) (lf 15503532199)) (node (lf 132505178546321) (lf 5682263785514463297550) (lf 132505178546321) (lf 132505178546321)) (lf 16175194321)) (node (node (lf 5570207763) (lf 878304193193394216) (lf 5570207763) (lf 5570207763)) (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 1117015867253129368) (lf 8191093040436098662420) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 17114816699)) (node (node (lf 10268876937) (lf 1135014321366990912) (lf 10268876937) (lf 10268876937)) (node (lf 8523341883) (lf 129753109913632) (lf 8523341883) (lf 8523341883)) (node (lf 15101321425) (lf 8191246169420499304480) (lf 15101321425) (lf 15101321425)) (lf 3391763)) (node (node (lf 35736342732825) (lf 1144013271063314484) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490512009) (lf 5460875831733246869512) (lf 13490512009) (lf 13490512009)) (node (lf 15369576617) (lf 129755526463556) (lf 15369576617) (lf 15369576617)) (lf 3342663))) (node (node (node (lf 9740205152083657170948) (lf 136352529252472) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342749833) (lf 8265006123018195828766) (lf 11342749833) (lf 11342749833)) (node (lf 8043744303020015894674) (lf 7231844330904412749838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859795)) (node (node (lf 83418980732527781374738436) (lf 954870334929666092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466967) (lf 1112477078017802248) (lf 466967) (lf 466967)) (node (lf 6510305365) (lf 1062958373643272212) (lf 6510305365) (lf 6510305365)) (lf 140204578824415)) (node (node (lf 837756402579759250) (lf 1117009268907638868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543137) (lf 98417297588260) (lf 4362543137) (lf 4362543137)) (node (lf 1603345245797105700) (lf 130852890460196) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359007)) (node (node (lf 123705863954577) (lf 6862891440528599253016) (lf 123705863954577) (lf 123705863954577)) (node (lf 1486246157188972610) (lf 1062930885046861832) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1007723) (lf 1071978765695696990) (lf 1007723) (lf 1007723)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 8264852997332330070040) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695939) (lf 7305604282303086018568) (lf 1695939) (lf 1695939)) (lf 16846282987)) (node (node (lf 6198790635083801870468) (lf 878296495538143256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959808035) (lf 7084324435803647606824) (lf 3959808035) (lf 3959808035)) (node (lf 5704818709) (lf 720654014295048206) (lf 5704818709) (lf 5704818709)) (lf 8121131093)) (node (node (lf 99516339658901) (lf 1116999921515298860) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 891787497708085256) (lf 1515687) (lf 1515687)) (node (lf 8389402653) (lf 8781650059574266019860) (lf 8389402653) (lf 8389402653)) (lf 1148553160883421374)) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 13288529990) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369789637) (lf 1062957275205369892) (lf 15369789637) (lf 15369789637)) (lf 3244321))) (node (node (node (lf 873787397950718084) (lf 3457383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1017911383462019235) (lf 6420178592157042720796) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (lf 69826572574767)) (node (node (lf 1215997190170861574) (lf 878297595318222876) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3154436111) (lf 7379562416274619760686) (lf 3154436111) (lf 3154436111)) (node (lf 14967038151) (lf 8781532962685419290638) (lf 14967038151) (lf 14967038151)) (lf 16443547829)) (node (node (lf 10671546515) (lf 878307492533633076) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 135805524885518) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 1062957274534281242) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889525313)) (node (node (lf 52228882882575) (lf 1080990367493259366) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412670172896167502018) (lf 16577839214) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808365639) (lf 114362363281476) (lf 61029808365639) (lf 61029808365639)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 8264952078723155656732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966972559) (lf 8191246156226359771144) (lf 14966972559) (lf 14966972559)) (lf 8855513644349823500462)) (node (node (lf 14026940559) (lf 954870333990141982) (lf 14026940559) (lf 14026940559)) (node (lf 4362444841) (lf 9150620990736868098106) (lf 4362444841) (lf 4362444841)) (node (lf 16711852233) (lf 1062934184387100692) (lf 16711852233) (lf 16711852233)) (lf 8389615723)) (node (node (lf 10330428900450345598984) (lf 1116999922454822970) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8254873627) (lf 135805524934676) (lf 8254873627) (lf 8254873627)) (node (lf 1843297) (lf 114359947362336) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 7010483411371519295630) (lf 900806796556959774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 40136939708425) (lf 129755661099078) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023721) (lf 14899216478) (lf 15504023721) (lf 15504023721)) (lf 3440961))) (node (node (node (lf 13355835527) (lf 107214061830190) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 9298275991627431346204) (lf 22542605918217) (lf 22542605918217)) (node (lf 8855446076609906966672) (lf 1062930885449515022) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811091)) (node (node (lf 10403094675) (lf 1008913530189774888) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 9150666047623862812768) (lf 1466515) (lf 1466515)) (node (lf 1007707) (lf 108861583835156) (lf 1007707) (lf 1007707)) (lf 1711438235534573684)) (node (node (lf 12416393353) (lf 1026930679290298440) (lf 12416393353) (lf 12416393353)) (node (lf 12953575583) (lf 98417029152800) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 1062971568588308512) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 10625756967207516225564) (lf 1008916277358231624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13490495625) (lf 1062927586511929352) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664420122824) (lf 1062971571138445382) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 6420241640352802766872) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925315) (lf 6051252706886319079432) (lf 1925315) (lf 1925315)) (lf 132507057627309)) (node (node (lf 7379454317793767399558) (lf 900827138058944536) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342130966965370924) (lf 7084360464600666636328) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916693) (lf 1062939681542668302) (lf 14295916693) (lf 14295916693)) (lf 8389566517)) (node (node (lf 7822122132367603810436) (lf 878304193596047406) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 1112503466297262088) (lf 1466519) (lf 1466519)) (node (lf 1567320846489042972) (lf 1071938083765469204) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023841377)) (node (node (lf 2214830101) (lf 1026943873429831776) (lf 2214830101) (lf 2214830101)) (node (lf 565315) (lf 16577593424) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1062958374717014052) (lf 16443613413) (lf 16443613413)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 8855148809891132719132) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302181903) (lf 108860778528776) (lf 5302181903) (lf 5302181903)) (lf 110621361578709332567834702)) (node (node (lf 9961593105864873598982) (lf 954870333855924252) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403384938639) (lf 8855301942174068244526) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150857) (lf 8191291195521168441358) (lf 14430150857) (lf 14430150857)) (lf 974951)) (node (node (lf 1253401) (lf 1026927929504596020) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 806234503185203220) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 1062971568185655322) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 1117024662070427760) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 2023552) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 13154385988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 8264979100320919928860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1513262256791076936) (lf 8191291192222633558024) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1974385)) (node (node (lf 10805715081) (lf 1080971123556745246) (lf 10805715081) (lf 10805715081)) (node (lf 1369129474180087848) (lf 8855446067257749012544) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101141145) (lf 7305631310497920057364) (lf 15101141145) (lf 15101141145)) (lf 8255266875)) (node (node (lf 88520954929289) (lf 954870336271843392) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126004372998078618) (lf 129754385825818) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329681) (lf 10738466848) (lf 70925010329681) (lf 70925010329681)) (lf 3326217)) (node (node (lf 8191210140627843072142) (lf 1080956279210246184) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512069) (lf 108863664685126) (lf 13490512069) (lf 13490512069)) (node (lf 16711999657) (lf 8191246189211708604484) (lf 16711999657) (lf 16711999657)) (lf 3227973))) (node (node (node (lf 1122313) (lf 109964250185800) (lf 1122313) (lf 1122313)) (node (lf 3825541129) (lf 6862999530218191224862) (lf 3825541129) (lf 3825541129)) (node (lf 5839167571) (lf 84671925010446) (lf 5839167571) (lf 5839167571)) (lf 2007267)) (node (node (lf 29138736029715) (lf 1116999921246863400) (lf 29138736029715) (lf 29138736029715)) (node (lf 93091568007182266614972436) (lf 9372081019704308629600) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255135771) (lf 130851816718356) (lf 8255135771) (lf 8255135771)) (lf 16980590828)) (node (node (lf 32437539397651) (lf 1135017070347386952) (lf 32437539397651) (lf 32437539397651)) (node (lf 17114325179) (lf 1112496871106445348) (lf 17114325179) (lf 17114325179)) (node (lf 15504023779) (lf 129753110544416) (lf 15504023779) (lf 15504023779)) (lf 3522841)) (node (node (lf 88521357631633) (lf 1135023663994601556) (lf 88521357631633) (lf 88521357631633)) (node (lf 14027399305) (lf 5903624711100845686792) (lf 14027399305) (lf 14027399305)) (node (lf 1117024664419893416) (lf 129755660681286) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 8264979098121896673304) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15906513101) (lf 7674566185375712411656) (lf 15906513101) (lf 15906513101)) (lf 8855504637150434525356)) (node (node (lf 11611119761) (lf 1026927927625547800) (lf 11611119761) (lf 11611119761)) (node (lf 368677) (lf 8855337967672552390696) (lf 368677) (lf 368677)) (node (lf 1098995421161226388) (lf 108861181181966) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980582645)) (node (node (lf 7822230220957885309060) (lf 963877534318641198) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 1071955126732570632) (lf 1368215) (lf 1368215)) (node (lf 69825498701915) (lf 108861986488346) (lf 69825498701915) (lf 69825498701915)) (lf 70927023808577)) (node (node (lf 87971467575444) (lf 1117015865977405536) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630403) (lf 16577708126) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1062963872275234852) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027448519) (lf 130851011411976) (lf 14027448519) (lf 14027448519)) (lf 132507192090855)) (node (node (lf 96217938927759) (lf 1080971123422527516) (lf 96217938927759) (lf 96217938927759)) (node (lf 130853629116558) (lf 9372026949020989390894) (lf 130853629116558) (lf 130853629116558)) (node (lf 16711950551) (lf 8781650056275731136526) (lf 16711950551) (lf 16711950551)) (lf 2023655)) (node (node (lf 18143619751945) (lf 1135014320561684532) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 16577101844) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579599) (lf 7231862355198526914592) (lf 140202699579599) (lf 140202699579599)) (lf 3227907)) (node (node (lf 122606352326799) (lf 1144050657881211000) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217821735768159698950) (lf 129755525972019) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 130855172161606) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 6912548903) (lf 7379562406379015110684) (lf 6912548903) (lf 6912548903)) (node (lf 132505178595473) (lf 8781650052977196253192) (lf 132505178595473) (lf 132505178595473)) (lf 8657969233)) (node (node (lf 936836693155233928) (lf 878296496611885096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1369155863667114024) (lf 9150666030031676768320) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1008923978503880856) (lf 90169885884436) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980598971)) (node (node (lf 101715631349909) (lf 1035935129564659776) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592287) (lf 882803943993278496) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 1062957274936934432) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 35736342749209) (lf 900815592649981998) (lf 35736342749209) (lf 35736342749209)) (node (lf 114912455614601) (lf 135805525426256) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175112361) (lf 8781650085962545086532) (lf 16175112361) (lf 16175112361)) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 125357412974692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342766217) (lf 8486340030305348829214) (lf 11342766217) (lf 11342766217)) (node (lf 14698586323) (lf 8781343811501069385742) (lf 14698586323) (lf 14698586323)) (lf 2056419)) (node (node (lf 46732801155093) (lf 878300894926897196) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 806222407751811080) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569883) (lf 8781532965983954173972) (lf 14698569883) (lf 14698569883)) (lf 70927023595583)) (node (node (lf 87421711769747) (lf 1026937276360065108) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 129753378906148) (lf 1581121) (lf 1581121)) (node (lf 55531981545509) (lf 114360215797796) (lf 55531981545509) (lf 55531981545509)) (lf 3277083)) (node (node (lf 106113677910169) (lf 1144046256412147824) (lf 106113677910169) (lf 106113677910169)) (node (lf 876623) (lf 7305577260705321746440) (lf 876623) (lf 876623)) (node (lf 8255299691) (lf 129756331769936) (lf 8255299691) (lf 8255299691)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 1335331) (lf 8486511163792654336024) (lf 1335331) (lf 1335331)) (node (lf 1941709) (lf 720650715760164872) (lf 1941709) (lf 1941709)) (lf 1957999)) (node (node (lf 112161729937540) (lf 1135014318682636312) (lf 112161729937540) (lf 112161729937540)) (node (lf 385063) (lf 8264925065921484406828) (lf 385063) (lf 385063)) (node (lf 12618104422856248672278) (lf 130851414065166) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980549861)) (node (node (lf 2080563207) (lf 1080971124630487086) (lf 2080563207) (lf 2080563207)) (node (lf 3825639465) (lf 738668407637180430) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 130852219371546) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590897)) (node (node (lf 18144022421519) (lf 1080989267981631588) (lf 18144022421519) (lf 18144022421519)) (node (lf 55531042054213) (lf 2023660) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1071986464693010468) (lf 130307497435301) (lf 130307497435301)) (lf 3326251))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 6862972507520915324956) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966972615) (lf 1062957273326321672) (lf 14966972615) (lf 14966972615)) (lf 140203907735727)) (node (node (lf 927837191354318991) (lf 878294296917508126) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4362461229) (lf 9150620987438333214772) (lf 4362461229) (lf 4362461229)) (node (lf 16711868569) (lf 6051225691885624573972) (lf 16711868569) (lf 16711868569)) (lf 1693419988264583224)) (node (node (lf 84626873552489231146975240) (lf 954870335869190202) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416524441) (lf 891794098066341908) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 8781388857392947822624) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3416479)) (node (node (lf 122606218076303) (lf 954848892573876252) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466154191170060422) (lf 1071964475467087940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 130855843250256) (lf 131407143297191) (lf 131407143297191)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 11745419427) (lf 8486511165991677591580) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353681) (lf 5903624714399380570126) (lf 132506252353681) (lf 132506252353681)) (lf 16175177937)) (node (node (lf 1812127763) (lf 878307491728326696) (lf 1812127763) (lf 1812127763)) (node (lf 417811) (lf 9372062987713613070400) (lf 417811) (lf 417811)) (node (lf 1117015867118911640) (lf 1062939681945321492) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 16846250171)) (node (node (lf 12416393365) (lf 1144021520621748288) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 129753110470688) (lf 4228243487) (lf 4228243487)) (node (lf 15101321377) (lf 1062958374448578592) (lf 15101321377) (lf 15101321377)) (lf 3178773)) (node (node (lf 53328528777241) (lf 1026922979286351930) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399365) (lf 5682236760618164142088) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 1071964472044535876) (lf 16712081609) (lf 16712081609)) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 138551552508028) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524425) (lf 8265105202209998159902) (lf 12416524425) (lf 12416524425)) (node (lf 1744981) (lf 7305631307199385174030) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450)) (node (node (lf 83418980840616371454885892) (lf 1008913530458210348) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 319511) (lf 806234502379896840) (lf 319511) (lf 319511)) (node (lf 8389402715) (lf 8781541973183208931348) (lf 8389402715) (lf 8389402715)) (lf 140203773386943)) (node (node (lf 981871590655615122) (lf 1135023667417153620) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8657575969) (lf 13154803780) (lf 8657575969) (lf 8657575969)) (node (lf 1603336999258325028) (lf 11006902308) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440927)) (node (node (lf 123708011454623) (lf 8264843990133075312664) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695949) (lf 8781316786604770230280) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 130857722445934) (lf 16040960235) (lf 16040960235)) (lf 3473751))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 9297870665461944008728) (lf 123705863938193) (lf 123705863938193)) (node (lf 1794255) (lf 7674539163777948139528) (lf 1794255) (lf 1794255)) (lf 139104396091621)) (node (node (lf 7379382255801213173892) (lf 878297595049787416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181131811) (lf 8264916056523206393896) (lf 7181131811) (lf 7181131811)) (node (lf 64327135043605) (lf 90169483231246) (lf 64327135043605) (lf 64327135043605)) (lf 8121131061)) (node (node (lf 117110136316053) (lf 1135014320024813612) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 891811141637423112) (lf 1515671) (lf 1515671)) (node (lf 8389304349) (lf 999880489727410196) (lf 8389304349) (lf 8389304349)) (lf 9408965512754617893054)) (node (node (lf 18143888236565) (lf 1117010368419266646) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567392) (lf 13959299123) (lf 12953567392) (lf 12953567392)) (node (lf 130307497681093) (lf 8781532974780047196196) (lf 130307497681093) (lf 130307497681093)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3506535) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 5436465167) (lf 1062939681140015112) (lf 5436465167) (lf 5436465167)) (lf 69826438324327)) (node (node (lf 1216014782356905990) (lf 878300893853155356) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449600047) (lf 7822284274044454305838) (lf 7449600047) (lf 7449600047)) (node (lf 14430036119) (lf 882783600880680974) (lf 14430036119) (lf 14430036119)) (lf 16443416757)) (node (node (lf 10671546503) (lf 900827139937992756) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 1071955127135223822) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664121374) (lf 8781532969282489057306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889394241)) (node (node (lf 52231030431759) (lf 1117019164512288870) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 1048627) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 122058944790596) (lf 61029808136231) (lf 61029808136231)) (lf 3375413))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 8412526031313100505116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040714383) (lf 1062958372837965832) (lf 16040714383) (lf 16040714383)) (lf 9372026984762365821102)) (node (node (lf 88520417992841) (lf 963877533244899358) (lf 88520417992841) (lf 88520417992841)) (node (lf 7583670313) (lf 9298194943326812946490) (lf 7583670313) (lf 7583670313)) (node (lf 14295834777) (lf 8781343814799604269076) (lf 14295834777) (lf 14295834777)) (lf 8389615675)) (node (node (lf 10330428900450345582600) (lf 1135014320964337722) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11585104751532957909018) (lf 1112519959777230868) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510338129) (lf 122056528871456) (lf 6510338129) (lf 6510338129)) (lf 3211529)) (node (node (lf 8191075032088930599054) (lf 1008893187614048286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120453641) (lf 129755660607558) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081639) (lf 15973843054) (lf 16712081639) (lf 16712081639)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 107214464483380) (lf 13355901063) (lf 13355901063)) (node (lf 2751782921) (lf 7084306415907579953182) (lf 2751782921) (lf 2751782921)) (node (lf 8855446076609906933904) (lf 8781316789903305113614) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 679987)) (node (node (lf 14161191059) (lf 1026927928699289640) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9372026976508780085344) (lf 1482805) (lf 1482805)) (node (lf 745499) (lf 114359142055956) (lf 745499) (lf 745499)) (lf 139105000128748)) (node (node (lf 6789122479188201341064) (lf 1035937878545055816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114341567) (lf 87969521131552) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 8781650066171335786528) (lf 7181475939) (lf 7181475939)) (lf 3408153)) (node (node (lf 10625756967207516225560) (lf 1080973871396290632) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490495625) (lf 8781289765007005958152) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664420122792) (lf 8781650087062056714310) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277151) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454617) (lf 9297942723055982067736) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 87970057289736) (lf 1925339) (lf 1925339)) (lf 139104127590573)) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966965354530) (lf 8486313014205142695976) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16443416773) (lf 8781388847497343172622) (lf 16443416773) (lf 16443416773)) (lf 7852564565)) (node (node (lf 7822230220957885309074) (lf 878307492130979886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 999897532694511624) (lf 1564839) (lf 1564839)) (node (lf 1567320846086340636) (lf 87971265249306) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70927023841345)) (node (node (lf 10805813403) (lf 1035951072684589152) (lf 10805813403) (lf 10805813403)) (node (lf 581699) (lf 14898937907) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 8781541981979301953572) (lf 15906676933) (lf 15906676933)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 9150296715071022415900) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 114358336749576) (lf 7449862223) (lf 7449862223)) (lf 110620845065368920025317422)) (node (node (lf 87420906365063) (lf 1008913529384468508) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458745999) (lf 8265042160611307880494) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868629) (lf 1062963870798839822) (lf 16711868629) (lf 16711868629)) (lf 974935)) (node (node (lf 18143619768341) (lf 1035935128759353396) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 738671710735466516) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 8781650062872800903194) (lf 123710025162911) (lf 123710025162911)) (lf 70926084087873)) (node (node (lf 122606352326811) (lf 1135039060579942512) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687899719) (lf 891820490371940420) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012120989734) (lf 114362497499206) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855876) (lf 8486340029205837201436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1513271052884099144) (lf 1062963870396186632) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 70926084202577)) (node (node (lf 14026940553) (lf 1116999920575774750) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862459154472) (lf 9150593972437638709312) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 16711950489) (lf 8191075026037589147668) (lf 16711950489) (lf 16711950489)) (lf 17114833147)) (node (node (lf 10805780631) (lf 963877535526600768) (lf 10805780631) (lf 10805780631)) (node (lf 137451504287898) (lf 135805524983834) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332689952801) (lf 7305793446681575456800) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 1318945) (lf 783720902826508332) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 129756331376691) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503794345) (lf 8781541999571487998020) (lf 15503794345) (lf 15503794345)) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 116561319952468) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 8264952079822667284510) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6107603027) (lf 7231817309306648477710) (lf 6107603027) (lf 6107603027)) (lf 2007251)) (node (node (lf 46730922074131) (lf 1135014319756378152) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716973625493) (lf 9298276037806919712880) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 9933160468) (lf 14967070931) (lf 14967070931)) (lf 16980541676)) (node (node (lf 10404368998033204142098) (lf 1144024269602144328) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819226783) (lf 936847139790258212) (lf 12819226783) (lf 12819226783)) (node (lf 15772459235) (lf 1071944680835235872) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 106113677910173) (lf 1080987065535823968) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646729) (lf 6051198663690790535176) (lf 1646729) (lf 1646729)) (node (lf 1117024664285675688) (lf 1071965571556163654) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773784) (lf 8486340027006813945880) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1712333) (lf 8191075019440519381000) (lf 1712333) (lf 1712333)) (lf 9298240007368015970476)) (node (node (lf 13758734481) (lf 1035935126880305176) (lf 13758734481) (lf 13758734481)) (node (lf 15906218149) (lf 8486511172588747358248) (lf 15906218149) (lf 15906218149)) (node (lf 1761367) (lf 114358739402766) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 2080579607) (lf 1008913530592428078) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 98415418540040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034719) (lf 114359544709146) (lf 53332690034719) (lf 53332690034719)) (lf 70927023743073)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1933363) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 8781587017975575740452) (lf 15369543845) (lf 15369543845)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 6862945485923151052828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966989007) (lf 9127854088) (lf 14966989007) (lf 14966989007)) (lf 140203907735783)) (node (node (lf 96217938911367) (lf 1116999920441557020) (lf 96217938911367) (lf 96217938911367)) (node (lf 130854635823246) (lf 8264979113515059462196) (lf 130854635823246) (lf 130854635823246)) (node (lf 15101255833) (lf 1071986463216615438) (lf 15101255833) (lf 15101255833)) (lf 2023639)) (node (node (lf 31338296188949) (lf 1144021519816441908) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526441) (lf 882803943187972116) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 7305649331493499338784) (lf 140202699579551) (lf 140202699579551)) (lf 3293443)) (node (node (lf 122608365609119) (lf 1144052856904466556) (lf 122608365609119) (lf 122608365609119)) (node (lf 8486466157489772093634) (lf 129755526881348) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 13288603718) (lf 16040911015) (lf 16040911015)) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 6912598055) (lf 7822284264148849655836) (lf 6912598055) (lf 6912598055)) (node (lf 132505178579089) (lf 1071986462813962248) (lf 132505178579089) (lf 132505178579089)) (lf 16175194349)) (node (node (lf 1204243) (lf 878297596123529256) (lf 1204243) (lf 1204243)) (node (lf 434227) (lf 9298239982621621616704) (lf 434227) (lf 434227)) (node (lf 1117015867253227672) (lf 7231862348601457147924) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816747)) (node (node (lf 10805780629) (lf 1080971125838446656) (lf 10805780629) (lf 10805780629)) (node (lf 8523358271) (lf 891811143248035872) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 8781532972581023940640) (lf 8657838113) (lf 8657838113)) (lf 3293455)) (node (node (lf 53328528793625) (lf 1080959577745129518) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646791) (lf 15839158400) (lf 1646791) (lf 1646791)) (node (lf 16711983305) (lf 999906878006476868) (lf 16711983305) (lf 16711983305)) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 126456924602470) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 9150422816960100646942) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698602707) (lf 6051252710184853962766) (lf 14698602707) (lf 14698602707)) (lf 2056403)) (node (node (lf 46732801187861) (lf 878307491996762156) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 806225706286743560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16846119067) (lf 882786899415564308) (lf 16846119067) (lf 16846119067)) (lf 69827243663455)) (node (node (lf 102815008792731) (lf 1035944475614822484) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592289) (lf 135805525065764) (lf 4362592289) (lf 4362592289)) (node (lf 64328208785445) (lf 122056797306916) (lf 64328208785445) (lf 64328208785445)) (lf 3293467)) (node (node (lf 123705863954585) (lf 6198808653873847435288) (lf 123705863954585) (lf 123705863954585)) (node (lf 876611) (lf 7674512142180183867400) (lf 876611) (lf 876611)) (node (lf 909419) (lf 1071986468585324638) (lf 909419) (lf 909419)) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 9150593950447406153752) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823)) (lf 62129856929839)) (node (node (lf 112161730035856) (lf 1144021517937393688) (lf 112161730035856) (lf 112161730035856)) (node (lf 516143) (lf 8855247897879028072492) (lf 516143) (lf 516143)) (node (lf 12618104419007622332438) (lf 9530507278) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549845)) (node (node (lf 5838725143) (lf 1116999921649516590) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 738668412200583182) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451359) (lf 10335813658) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590881)) (node (node (lf 34636831121423) (lf 1117018065000661092) (lf 34636831121423) (lf 34636831121423)) (node (lf 11953868501719538221060) (lf 15972810803) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134705543946405) (lf 129753378979876) (lf 134705543946405) (lf 134705543946405)) (lf 3178801))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 95119098552453) (lf 7084333436405832597532) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040714439) (lf 8781532959386884407304) (lf 16040714439) (lf 16040714439)) (lf 140203773452463)) (node (node (lf 927837191354310790) (lf 878297595452440606) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4362461225) (lf 8486511182484352008250) (lf 4362461225) (lf 4362461225)) (node (lf 15101239497) (lf 7305604288900155785236) (lf 15101239497) (lf 15101239497)) (lf 2040053)) (node (node (lf 10330320810210796666888) (lf 1008913531397734458) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711622825) (lf 936847138716516372) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 738678308409212960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3514795)) (node (node (lf 122608365592731) (lf 1008892088102420508) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466157489704943750) (lf 936857586157355078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 13959692368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440955))) (node (node (node (lf 13355786375) (lf 107212853870620) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 9150611967044938924060) (lf 11745419399) (lf 11745419399)) (node (lf 8855446076609906966728) (lf 6051198666989325418510) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507124990160)) (node (node (lf 5570256915) (lf 900827139132686376) (lf 5570256915) (lf 5570256915)) (node (lf 1482931) (lf 8855446071655795523656) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 8781388850795878055956) (lf 1794139) (lf 1794139)) (lf 9372081034554964132026)) (node (node (lf 101715631349897) (lf 954873085252239432) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523341855) (lf 135805525032992) (lf 8523341855) (lf 8523341855)) (node (lf 123710025113761) (lf 8781541979780278698016) (lf 123710025113761) (lf 123710025113761)) (lf 3195157)) (node (node (lf 53330676293657) (lf 900825488254632000) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027399365) (lf 6051171642093026263048) (lf 14027399365) (lf 14027399365)) (node (lf 16712081577) (lf 8191291226307494019142) (lf 16712081577) (lf 16712081577)) (lf 3195211))) (node (node (node (lf 110510650499205) (lf 139651064135806) (lf 110510650499205) (lf 110510650499205)) (node (lf 828755251310133384) (lf 8486511167091189219358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5704933445) (lf 8191075022739054264334) (lf 5704933445) (lf 5704933445)) (lf 2007157)) (node (node (lf 83418980840616371656237060) (lf 1026927928967725100) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123072213014) (lf 12013600776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107602973) (lf 891794098670321684) (lf 6107602973) (lf 6107602973)) (lf 1148555360443678942)) (node (node (lf 981886983952629915) (lf 1144030866671910996) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11806492703664705568800) (lf 16577495108) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13134604253569890156580) (lf 7305793448880598712356) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490079)) (node (node (lf 88521223381137) (lf 8412417942723020161048) (lf 88521223381137) (lf 88521223381137)) (node (lf 1679555) (lf 666607520231620616) (lf 1679555) (lf 1679555)) (lf 15906726115) (lf 3490135))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 123708011454621) (lf 6346436649659320827928) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925327) (lf 1062934183581794312) (lf 1925327) (lf 1925327)) (lf 132507057823917)) (node (node (lf 7379454313395251101828) (lf 878300893584719896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342104577880981538) (lf 6641611585233067819048) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 12544308434414017740820) (lf 7231862345302922264590) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8389566565)) (node (node (lf 117110136348821) (lf 1144021519279570988) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 1112497968739041288) (lf 1564851) (lf 1564851)) (node (lf 1567320846489043028) (lf 1071986463619268628) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023841401)) (node (node (lf 2214830107) (lf 1135024766928781398) (lf 2214830107) (lf 2214830107)) (node (lf 106115624272032) (lf 13960110160) (lf 106115624272032) (lf 106115624272032)) (node (lf 130307497681061) (lf 882795695508586532) (lf 130307497681061) (lf 130307497681061)) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (node (lf 55528088969251) (lf 7084261378811794538524) (lf 55528088969251) (lf 55528088969251)) (node (lf 6375989319) (lf 8781388844198808289288) (lf 6375989319) (lf 6375989319)) (lf 69826438324271)) (node (node (lf 1216014783430647814) (lf 878307490923020316) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7449468943) (lf 8265006131814288850990) (lf 7449468943) (lf 7449468943)) (node (lf 9076798001593970114710) (lf 8781541969884674048014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991351)) (node (node (lf 14429708439) (lf 954870335466537012) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 806232304161914900) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424395685918) (lf 8781541976481743814682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926621089889)) (node (node (lf 86441664369572614550798358) (lf 1135033563021803622) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 1466496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 15839297604) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 8486313007608072929308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 8781541966586139164680) (lf 1712209) (lf 1712209)) (lf 9372026984762097385646)) (node (node (lf 114908697059465) (lf 1008913529518686238) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583834157) (lf 9298276008120105762874) (lf 7583834157) (lf 7583834157)) (node (lf 16711852185) (lf 693635715065659412) (lf 16711852185) (lf 16711852185)) (lf 8523833451)) (node (node (lf 84122774184073) (lf 1144021520219095098) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454618) (lf 98416223846420) (lf 104466155454618) (lf 104466155454618)) (node (lf 8657838175) (lf 15839002656) (lf 8657838175) (lf 8657838175)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 783718703803252776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 135805525344326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175128777) (lf 1933440) (lf 16175128777) (lf 16175128777)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 107214867136570) (lf 13356032135) (lf 13356032135)) (node (lf 2751766537) (lf 7084324430306089467934) (lf 2751766537) (lf 2751766537)) (node (lf 8855446076609772716176) (lf 666610818766503950) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 111830139851395718072385586)) (node (node (lf 7748434236364146507923) (lf 1035935127954047016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 9298276029010826690656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087579) (lf 122055723565076) (lf 6376087579) (lf 6376087579)) (lf 139105000128748)) (node (node (lf 1269787) (lf 1080973874818842696) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 12013830180) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 999887086797176864) (lf 7181492323) (lf 7181492323)) (lf 3424537)) (node (node (lf 10625756967207516209176) (lf 1117002668415320136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1712329) (lf 639585922467348488) (lf 1712329) (lf 1712329)) (node (lf 1080990369708572840) (lf 999907977518104646) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 8486313005409049673752) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173398220994) (lf 7231844327605877866504) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9298240007368016167116)) (node (node (lf 10537279621) (lf 1008889885857701912) (lf 10537279621) (lf 10537279621)) (node (lf 1342130966965370914) (lf 8486340035802906968104) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14295802005) (lf 738668412804562958) (lf 14295802005) (lf 14295802005)) (lf 7852564533)) (node (node (lf 7822230218758660702340) (lf 900827139535339566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 129754385678344) (lf 1564823) (lf 1564823)) (node (lf 1567320846488993820) (lf 1062939682347974682) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70927023808625)) (node (node (lf 10537361557) (lf 1080987063388209219) (lf 10537361557) (lf 10537361557)) (node (lf 680003) (lf 14899634270) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 891802894763343908) (lf 15906676901) (lf 15906676901)) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 9297870667660967264284) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989263) (lf 122054918258696) (lf 6375989263) (lf 6375989263)) (lf 110621361578709332567638062)) (node (node (lf 96216999387271) (lf 1026927927893983260) (lf 96216999387271) (lf 96216999387271)) (node (lf 104465350049934) (lf 8486511175887282241582) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430150809) (lf 8781587005880947834894) (lf 14430150809) (lf 14430150809)) (lf 2040055)) (node (node (lf 13745439023113) (lf 1080971125033140276) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622761) (lf 1112479277846396948) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 1071986464021921818) (lf 140202833862815) (lf 140202833862815)) (lf 3162371)) (node (node (lf 88521357582479) (lf 1144046259834699888) (lf 88521357582479) (lf 88521357582479)) (node (lf 98530627489893313900199942) (lf 936856486645727300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911075) (lf 122059079008326) (lf 16040911075) (lf 16040911075)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 936823497874341896) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8657969263)) (node (node (lf 14027071633) (lf 1135014319085289502) (lf 14027071633) (lf 14027071633)) (node (lf 1369155863667130412) (lf 9298167925027583557696) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 16711753881) (lf 1062937482922033172) (lf 16711753881) (lf 16711753881)) (lf 16980599019)) (node (node (lf 10268893321) (lf 1008913531800387648) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 1112519960179884058) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 7674728328156437577760) (lf 70925010329633) (lf 70925010329633)) (lf 3211535)) (node (node (lf 18144022470681) (lf 810743600102408238) (lf 18144022470681) (lf 18144022470681)) (node (lf 14027399367) (lf 129756332187728) (lf 14027399367) (lf 14027399367)) (node (lf 16712081637) (lf 891820486949388356) (lf 16712081637) (lf 16712081637)) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 117660831580246) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 8486313008707584557086) (lf 92919941079177) (lf 92919941079177)) (node (lf 102157552558725185994768402) (lf 8191048001141289992206) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2007219)) (node (node (lf 29139004497941) (lf 1144021519011135528) (lf 29139004497941) (lf 29139004497941)) (node (lf 828761849185206420) (lf 9372063014101892137072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16846151899) (lf 8191237155624174780436) (lf 16846151899) (lf 16846151899)) (lf 2089087)) (node (node (lf 10404369013426501156891) (lf 963886881576763476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17114325167) (lf 129753378349092) (lf 17114325167) (lf 17114325167)) (node (lf 15772442787) (lf 107763145932836) (lf 15772442787) (lf 15772442787)) (lf 3195163)) (node (node (lf 123705863954589) (lf 1135030261064368224) (lf 123705863954589) (lf 123705863954589)) (node (lf 647235) (lf 81372987424776) (lf 647235) (lf 647235)) (node (lf 1925227) (lf 1062971571809534032) (lf 1925227) (lf 1925227)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3391845) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624741008) (lf 9297996766251510611992) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15906480325) (lf 1062937482116726792) (lf 15906480325) (lf 15906480325)) (lf 9298226494919463764140)) (node (node (lf 94568470151300) (lf 1080971123154092056) (lf 94568470151300) (lf 94568470151300)) (node (lf 15839109284) (lf 7084333445201925619756) (lf 15839109284) (lf 15839109284)) (node (lf 47834326425623) (lf 122055320911886) (lf 47834326425623) (lf 47834326425623)) (lf 16712114389)) (node (node (lf 5838675991) (lf 1026927929101942830) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 806225706689396750) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 122056126218266) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743041)) (node (node (lf 18144022454287) (lf 1144037463741677664) (lf 18144022454287) (lf 18144022454287)) (node (lf 1859779) (lf 1933491) (lf 1859779) (lf 1859779)) (node (lf 134706081079493) (lf 1062971568856743972) (lf 134706081079493) (lf 134706081079493)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3473779) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 7084306414808068325404) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040730831) (lf 7305793433487435923464) (lf 16040730831) (lf 16040730831)) (lf 132507192058031)) (node (node (lf 927828394321764486) (lf 1135014318951071772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1071961176664227982) (lf 8486340042399976734772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711868617) (lf 129751902584846) (lf 16711868617) (lf 16711868617)) (lf 2039929)) (node (node (lf 31337759285257) (lf 878307492936286266) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 891794094777851924) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 8191093047033168429088) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3318163)) (node (node (lf 122606218076311) (lf 900803498022076440) (lf 122606218076311) (lf 122606218076311)) (node (lf 7896134315035445444742) (lf 129755526389828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 122059750096976) (lf 15503777959) (lf 15503777959)) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 11745435815) (lf 8412580074508629049372) (lf 11745435815) (lf 11745435815)) (node (lf 123709085524113) (lf 129751499931656) (lf 123709085524113) (lf 123709085524113)) (lf 132507192107217)) (node (node (lf 1812111379) (lf 878300894658461736) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 9372026958916594040896) (lf 483379) (lf 483379)) (node (lf 1117010369560772760) (lf 7305649324896429572116) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 17114816731)) (node (node (lf 101715094446217) (lf 1116999922857476160) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341791) (lf 936847139521822752) (lf 4228341791) (lf 4228341791)) (node (lf 70925010214945) (lf 882793496485330976) (lf 70925010214945) (lf 70925010214945)) (lf 3326223)) (node (node (lf 53330676293663) (lf 1080962876280012852) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512009) (lf 130853897240686) (lf 13490512009) (lf 13490512009)) (node (lf 16711983273) (lf 1071986466840494148) (lf 16711983273) (lf 16711983273)) (lf 3227975))) (node (node (node (lf 9740205152083657170950) (lf 131954482741360) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12416524453) (lf 7379562407478526738462) (lf 12416524453) (lf 12416524453)) (node (lf 14698569875) (lf 87970459942926) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 83417800140907063963435012) (lf 900827139401121836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466983) (lf 666607519627640840) (lf 466983) (lf 466983)) (node (lf 1126021967331868826) (lf 8191246162823429537812) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 115457138711704186634616894)) (node (node (lf 120407194837147) (lf 1080980471888609364) (lf 120407194837147) (lf 120407194837147)) (node (lf 8657575999) (lf 1071955128611618852) (lf 8657575999) (lf 8657575999)) (node (lf 1603345245797105732) (lf 15839035428) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3326235)) (node (node (lf 106113677910161) (lf 6641530511643681980440) (lf 106113677910161) (lf 106113677910161)) (node (lf 876635) (lf 8191020976244990836744) (lf 876635) (lf 876635)) (node (lf 876643) (lf 129757271294046) (lf 876643) (lf 876643)) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 9150620972045170425880) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 7231862342004387381256) (lf 5436465223) (lf 5436465223)) (lf 69826572574823)) (node (node (lf 112161730035844) (lf 878288799225069596) (lf 112161730035844) (lf 112161730035844)) (node (lf 385039) (lf 8265006130714777223212) (lf 385039) (lf 385039)) (node (lf 12618104422856248573974) (lf 8191237152325639897102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980549813)) (node (node (lf 10671562903) (lf 1135014320159031342) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 12013649934) (lf 8120639541) (lf 8120639541)) (node (lf 69825364418591) (lf 7305793443383040573466) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849)) (node (node (lf 52229017165839) (lf 1135032463510175844) (lf 52229017165839) (lf 52229017165839)) (node (lf 11953940559313576148996) (lf 15973376110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074083391570215076) (lf 1071946879858491428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211569))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 8264925057125391384604) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165199) (lf 882780302345797640) (lf 13893165199) (lf 13893165199)) (lf 9372026984762366017742)) (node (node (lf 9731956873) (lf 878300893987373086) (lf 9731956873) (lf 9731956873)) (node (lf 7583686697) (lf 9150593969139103825978) (lf 7583686697) (lf 7583686697)) (node (lf 16711950549) (lf 7674539170375017906196) (lf 16711950549) (lf 16711950549)) (lf 2039993)) (node (node (lf 10330428900450345598996) (lf 1026927929907249210) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1531963) (lf 999897533499818004) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 107762877497376) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3547567)) (node (node (lf 122606218043535) (lf 1134992877669023772) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 1112503470458011718) (lf 1646665) (lf 1646665)) (node (lf 16175128805) (lf 15839510622) (lf 16175128805) (lf 16175128805)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 107212988088350) (lf 10134610055) (lf 10134610055)) (node (lf 15503581351) (lf 9150620974244193681436) (lf 15503581351) (lf 15503581351)) (node (lf 8265082710607389065360) (lf 81373390077966) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958563)) (node (node (lf 82814444134824463330082835) (lf 954870334661230632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1532083) (lf 9298167929425630068808) (lf 1532083) (lf 1532083)) (node (lf 778331) (lf 738671711339446292) (lf 778331) (lf 778331)) (lf 2072701)) (node (node (lf 10805780617) (lf 963880284506996808) (lf 10805780617) (lf 10805780617)) (node (lf 12953575611) (lf 1071955128343183392) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 8191291205416773091360) (lf 15101206689) (lf 15101206689)) (lf 3277077)) (node (node (lf 10625612834976808796184) (lf 1080969473349779520) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 114912455598217) (lf 78074452492296) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174882985) (lf 1062963874556936262) (lf 16174882985) (lf 16174882985)) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 878287699444989976) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959808045) (lf 9150593953745941037086) (lf 3959808045) (lf 3959808045)) (node (lf 5704933397) (lf 1062937482519379982) (lf 5704933397) (lf 5704933397)) (lf 8389599349)) (node (node (lf 86321931657363) (lf 1035935128222482476) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515699) (lf 882780298319126536) (lf 1515699) (lf 1515699)) (node (lf 8389402709) (lf 1062963871201493012) (lf 8389402709) (lf 8389402709)) (lf 1148555360443678910)) (node (node (lf 981886983818403986) (lf 1008923977362178134) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115624272032) (lf 13288128563) (lf 106115624272032) (lf 106115624272032)) (node (lf 1603345245796859940) (lf 7674728330355460833316) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3178785)) (node (node (lf 106113677893785) (lf 9150287705672744402968) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794253) (lf 84671522357256) (lf 1794253) (lf 1794253)) (lf 16846266603) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p28490 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54e18a815305da04227a8c7c90e893a8e21e840e905b10ec751480f901e20b22c8c5830b2219ea7a7c6f10c5d3d3602082469e97016402d83148e971f043a5408d878a1132045c08b001e0232713c3e709b1093616481e6848b0bf43338e270f61004e126801304893d2603082ab01713d1e3bf81e29e8b0fb40424f4384f60c523dcc2fd0f8a1ee23b7c84d0edd3d0601e82489e7f0cd41bf4f3d8ca637aa79dc39108220e92799c4f103763cca79cc55908b93cde1c88045074d382e16f8e0a9e6b253c4ad871112ad2016402882b0f993cce0bd8017016d3cc636b87009d9310547644f2f80ae00d40414f2d91a623d415e88f09e57024c434434b85be0d2a794c12b05ca043a793c3030561208642188209e4b142c791c5551b7920d641a86669e4300ec0c780e302213bbe00c82468efb204c3be475d83763bba03cc84d0eb901de03c800100ed3c7e06b81708edb1db442587c69e3b030c76447f990861fe278dc25705610d2616f83489e33015c06380b69e2f077c3b6884b0efd3bde02b8ef69e2b015c01980bf010d1e1e3e087869e27103c300c6030c0219ea788c32d06fd3c3e21184211bc93c3614f80a29e1704ac0854f0989e205f244fc89f03ee229a783c6d306913c161cb867a9e03063478080989e070cd41c04f0187fe05ea77fc3f11d793bf60a880849df715240f14ef9825601c23c2c82b0f091e4e3c9884b0f393bde05f80b8900721344014ef580ae02fc05b4ef38722106401f8595074d3bc602b80c5016d3bbe07184f102f53bb622882d31dd71e8c3f64ee98d6a1ac42a04ee78d6a1ac429b4dd5884210646ea477390561dca772c2af0c913b8e1fe8ee185c60b840114edf84ce08ca6eacdd5083e10942a183ff07f615442a98ca51b9e3b7c6ab4dd58aa237523d1c80f0f453b7e25181b30a713b763f788071db7112c1f885089db3106c04f4ed784f6055c0444ed5835e06c418a4ed384a608f2768c55308a114fe20c809e8a7714fc202853a9d9f101c20685389cdf1ac41b58e6e8e031ac4380410385ba040c19882f28fc71f8c1fc4ecd8f921f9a765c3391d193b261f3845e8e8f20f43a34ec78bba1362762c36506720e1a1a2c2d702d20d12761c2d706893b0627381a102d93afe10183849d7b035c0b64ebb8e9e1f2642687c89d73196422e4eb7871a10ac02a83b1014a3ad63eb883d0ea13ace292844f1012212c3f24eb181e60ba23ddc8570f753a7e1b68e9e8f4f0d8474f473b8e761e9c17445818b0219ea757c11d08d61272756c1c905d13aae358852b0e020c3c2534e779cee0ba2754c3e708b93a9e329864f1be13a960af80849cff0b5473f47ad85ae0d5c0b487ac9cff1a1473f47ad8d4e0cac08a87ac9d47128c29c4ea186c60e1a74fc257055d39fe353831f1cfd3a7633a86e89d370dbc32146e78d361b9a74cc3351d1b0d941c04e53855e190a3fac6a70d06383c35d8e8d0fe91eb60d382fd1ca61dea39fc73f0f590ba616a82e89d2f1ac436686fc9d2b3a1c0a04e93840e0e12748c45b0ac13a3e16e832d0d3e0bca746c857107d38263538e8c8f2320c43c847af85be38223a0c2fd0f5e1d04746c83f0d753a2e19683809d1318243754e878e7a211a17ac2dd05e93a1631d82b29d070b7419682f28dcf18143734e8186521a9c16a8685045639fe35d82e7039339c442041c5838a0c3c0e44e7d8d3e1ba273dc365070d1d9e42187669cf31fec411c831104539de739813e90671d0441986669ceb1d7c3b14e738eca39c642987a69cdf1b643804e6d8e821ebc17e481d90ae2072735c13f1c4b0bf471287629c5338a470746e58c261b92734c20d1c59399e1f6815f01111da61e08b048e7b1cf43b44e6585be1ac436c867a85e30b741784e6382b20222545c81d10ae1d8a3afc8570fe90ad636686fe85670acc18682b48ddb20ac3af42ef85ba0bba375c6ed0cd21baa1a6c2df0da60d321c4c325063e2a2a1a3c2df068d0e161c48301070939865688ae50e522ba2576cad315da1c345774e5f86ca1c0272ec1911cb700ec04c4e5989460eda72bc295083600f404d47cb907a1f2a72ac30d0701127e356849e9c0f00fc7034e5390861eca1dcc3930771394601f84190135393e19a833b042d14b605b80b9010e0214093836d067638320b9c41508660e4c03180c3076e008c22f809908ce02dc091817306da14b40f781c69c9b212c3c947999056201239bc7370f31392e2fd840e9c9305440844e478f9e1e3e407878e9c8b13b433d4e438cae17ec3094795909a1e52720c0551c7f0a9c0534e3d8e9a1e22709ce130f2938ee278840e9c7310dc32c84609c6f196c3094e358062099c1e18e33809e01ca718c5f505420a22717c33d04f938b619b83869c57126c714c6670fee389e42988348fa7212c3e94e2590ae1eba711c13303c1388602a80a69c3f104c32b843708c138761b886cd0201386e0538e1987e60a223a6c84b0e99052e0a583149c2f212c3b64e158ede384e426874e9c23105404d478d907a1e32233c4390171119623283fb08cd383e235849a82031ac4297870081ff03fc08080229c1b1acc12c83149c170dac704c6d90695381e20c83a69c0b1ac431e8e0384be16f2700c5630af137fe18c82d504620b9a6fec6ab0d5a2b8211ec5630b5108de11b823d0045284618c83231421) (ReplayFast.packedGroup 6 0x5c614080cb00663df464a80571d4a3df464a8171032233946dc82810196395c6b9802d077e3dfc7bd41719b720a040658e571ae608740c68d1509ca05c43e787c70e6e385c7188ebd1b7606547c4c4451de93dfe1f182809efb0e346dc82810196395c6b9841b006608740c88ce5005a063468a80d702e2060c5c38b8b00aa0a7c39c87330fa2201c3b887971d8238c41448db71b7617bc2208f7f1f12368c2418f6102be15c4042801b1ef93e261c883a7074a103c2c2859708e711cc277867a9eff0efc1f18f7b87de368a3f8c3e3010911fe20b83cd0b363d221fac58d1e910fbe241839c850336e414080c11cae35cc616819119ca009c0c68d1509ca035c0b88183170e2e145c48b8b043a0fbc6d6843f00c621447dc819503660a6475e8db70eea1dc470b878f0e6e2004143828906820d0c1fa85f50bee1ccc6dd804b009a3c6476a831704ce1cc411a82330fe21a3c404847f0a1a14242a386e287df36e414080c11cae35cc10e8c2d03223394013818d1a2a035c1d48da309063e8a1d4cdb9050716341f0882a850332541408da3050636b46168db91efe36ec2fd843d0b66195431f864306de0abc12e885685030a0c6d68c2d031a34540c88ce501ae36e420d8171007e0a046b9826700920a7c10e8f7b07de0fd47c480a6850710ac616819119ca009c0c68d1501ae060c6dc83a91b7617ec7cc8da30786120c1418fa3073a0a143e38e171e3d3e661c6804919ca009c6dc803f10961d3c006821b043a35cc14a859b048e092c7cc832f05e50ea6215838d185a01240c88ce5004e063468a80d71b72106c7bf8da3007e3d543a7800d043608746b982950b36091c12583a9065e1a941794f7d8caa3df47de4fc18dbe183a7dfc3cb074d0116022859b07513ef67d4860e9f77035c68a4fb9817207ac05e45818b1616027dbc36f0dfd3ed61ea88309f6715e440b87da9f630fec7d7c4070c253eb641187b09f57123c1d44fa98dbe14320b8cdb90522106c0b880331f4f032c04d417182e230b27d2c4311ea905c60b882931ae53e8e1c5804f07861ce43e8839c82e336e472b80c1192a01240c88ce5004e063468a80d709ca106c1488183053e05c46d682811b46163c7bf8dbb1f4317ec32a86129eff10c42fa82828503166c7bf4171871a38843a7876f001a0a040b84f9f8bfe17f47cec489091a19ea0aec4df0a11052e0ae814a9f37163c1234f99882e165c30b869d0751216601c848f1ef11bde3be88590ded3e5e34e86e89f2b0efc7b94f938e721f427c8c0d7031205b2091c315024604940114f8f8e9a02927c6c7730ea6029275ec183031a064468a8ebd19c93e2e3a780a49f13384c1444f87843a0a227c2c2e508f63c827c1c5b307693e063e384e50f650a0e01580490716060c0c681911a2a339427280d70f6e1f8c3a787770e723c7c14180a69eff0f2c4154e3b888238ea7bec4dd09be103c2208db69ef700a439787430f1201cc11a83bf0ae20e9a7bcc3e307493dde02e80229eeb0e9404284af076d3dce25183b49ea33d441cf47c589ca137c68a87c51b6d3dc67b682889edf20042844f6d8f361f8a7b5c419007e02627b4c809103d1f0e154828886fb1f0c1be43b3892a0eca7b3c4df0fc53d9610f80229ec711ec08545898b12167433d4f6189060e820a9c3e10745010602081529ebf203c3164f1f89ca3c7a7aec0e302f53d6e2d986429eb301240524f57887a0eda7aac0491c7d3cce21f806301793c3e2e284d89e0f0a7c054428b853e0a2a76bc27901113b4e36c836b06913abe1538e209cb306847608e0f800a029242bc3d50771214e2d983b890a310fc03180b6909b1d34425c29f1c41210e3a6883d809220ee14f80a68a5b015c296408d883e02323d6c1cf0f5920e601a8ed6906f1ab475748358d563b4a418c43b1cb108f6355823c8b571aac2d545ad8d5616b22d3c6ab0b4d16a635585a8873b0e2c1ce43a187160e821cfc38b073d126e356849a90331ab470746b98d4e1ae235dc6a70d751276356849c8def1aa437b43b3871a0eca1d8c38d07610b9e16a82e685d70b5417543af871a0eba409c2df1e0d1f162218f328f83107c787476b8f8a1daa3acc8430eb11ce63e087388f371f043cd47778f821dda3b0c7c10ec11d5e3e087568f6f21343db400d909a00323c5c84d0f151ff640987fc902f20c440c480990a620d206fc85301bd1fc642988508fc3214c40b477990ae1de2237c83d08dd1cce41e87328faf20f43eb47b390961eca397c84b0e5d1f7e42588088ccf20ec33347dd9072199a3edc8370ccd11be3f8846e87f31f7c1fc47b78fba0fe23dac7e107f11ece3ed83f885fb1edc17e47b18f6a0bf23acc7b305f91cc63d882fc81bf1d6406f400d8e62003239cc73900191cd639a800c8e671ccc006472f8e5e0032710c42b1c413d2601c83a6856b1ac415a4e5f8d62397a1c4c32907110ef61c983bc876b0e4c1da46fd8d621bf2508c32514211c1635887048dff1ac437f4479872a11e21d2c39107491c0e358870281cf0b8c07342f385ba0bca701c6b31c0516f635985bc9bff1a3c6ff43bb87260eea1dbc393076d0e8e1c883a287530e441d443a787220e9a111c2e10445129e35a84a69e3311147a44e0788723c626fec6a71bf920ae1c88e06901b20ac4064f5380ba054401a83d70109)) (q (ReplayFast.packedGroup 6 0x934019802f01fa35cc6dc8fa11b7640461498e3081fb09e4009824705ca006480880fca06b33941d48da3049a120c02a8033005e026c148884b0e9e1e543e4880304523d8400585711b7204b46dd829f0bf61954144860f07ee3ea2114c24d006633941d48da3005e0e2c03c87c9001a03ec1d0821b0451406e64a842b00aa339403a8d4320363452114c2e5045215c46b98279049140561eb852c9f273e4c1ce452d887e01741dc852d076d03de07b8dad049a33941d48da300ea350c7f28db71ff701741c983d7106113a602e901481ef09341d48da319ca01d46a180f709d232547f58db71fcb120c1f78f93900a05722b4c31f0d7113a61d48da319ca0fe61f7884d0f8d03de68a80f7192a0fe427444eb86260ac21fcc3a91b460e2c67280751a86107422184451b6e36ec7ca84e70ee617d41fc44e9849a03dc64a8ef5017e015c01984e9023e3d12274cef51dee0db405f805700662e1c5c583ed1e86021a242c21d1f2504b61488e3081ef339468a83a91b4601d46a18b851712065c215805501ae00bc7c580a50e9e1d443a980790ede1f243eb87851fca3e540b683b1075e13a42758569073a121440486670fee1cfc24d812d01ee0874173424d8752368c6728483049a01d46a18c2d026640a46d68393087e018c81a83bf076e125441888531b6e36ec26f854902ba10b440087df1ff6148281ac483005e0fbc819c7cd0fa21bb43a5902fa05e03e2814c02f009e40a2818c3d510a540be0028070a05b018c7dac3931f6940ae23d839c9f2b035c7fe436b8db20dac37f424d849a3c8e20d8db8849b40ac6d68c2d192a012403a8d4319ca04cc1d48da30b2e36dc21d90271f2a16cc8158dad072601d46a18c2d192a012467281330b2e36dc1d48da3204e10ec7ca8dbb0862406c68a84f1081e093403a8f231a8509362f78dbb086216841d48da300ea350c6728049026600bc7aa82a70eaa1d443a9880f0e8e1e14316824d00dd409e024802f204d40ae6168c95009201d46a18ce50752368c01790298786409e0b890258e8a408e3e483ef805e0fba7bac057079a10fc7ba4feb888606ec77a4597833e15247f545858b0a165c33d5021a03a36da80fc79907f140760ae8fe10eae201a80dc0d71f194066316880f0ea93bfe0248efea02f0f241d24f8b871a01540cb800d1f1540561ec8852a0270b941194157862a055c7975011825602227a1c2731e85058e0b1814f0629403e21687b288f311e433d500d86620bca805c0bd09ea0d9c1a4500987362542803c21b1c6140160df81c1062905762a4815c950b0af4542500381c605fa800c40f02fe1b6c1a44583874a0e9c2c18f9c909f213c3714fff8e8e38d27fec19909ce05b27fdc6f11b793fe62fa8dba9fef17bc2074ff58d321afc1784ff3882e3fc624783a49f1b13940cb8f8d02d93fbe3008e3a9fdb384c0544fd987263f627f5cfe11fd307847f3c7850ea5398e01a8e629fcb04d40ef831901ed3f8e03383149fc310bc7f04eff832e3bfc0524fe1833e02927dcc4a108f13dee15480a88f1317ec71d434387aa36b20b8c13300e101d603a83bf1ef636b40b88c95018210fc031834282e301d47bd8dad07260efc0b88db908361cd461687891b460e2c7dc800f106236dc21784df10a636ec7edcfa51f773ef43a74853887a214a7dcc3bf0f12368c1c58db902e2106c39a8c2d00923f746b982671fb6027c148829f043a3ee43a787510f1600343a3823301aa01bc172812b01d604246724fb982e236e420d8735185a01247bd8dad1f4a3ee405347899b7205c47ee8d7308361cd461682671fb600fc415853f0ae20a4410e82350f121d347268fba9ef70efc0b88db908361cd461683c31b461f162c6882a80eb05c46dc841b0e6a30b47ed80751b5a3dec64a80c10f8a214472e8f6b032a06ac6728da31a2a120c7c8876d07393dee6dc81711fba35cc20d8735185a099c7ed804900e61d143a187950f921d347dd809f007600fc7bd8ce49f7736e40b8841b0e6a30b40248fdd1ae60a4470dc29f043a386a03ac1711b72106c39a8c2d1fb63f746b9838d009e3f8464a80c100ea397404c8f6b19ca00440078da3090602dc10e84051f4605ec7dd4fe182e236e420d8735185a013c7ee8d7304ce3f6c75a80728e6b00cc06580988687214405c83b9036216cc1a0c5b7056102761a08343048901d66dc81711fba35cc20d80c1013a087472e8ce50522099c7ed8195036606ac6db8d1501ae139c39a800d0e661e3c3a28771046601d4077816c81d70874149823301d61cca7efc5b30bcd3f7620d8295007a027a7edcdb9083605c40128029013e0a546b94fd98bf63a8a7ebc43d087636ec6db82a71fa90fd620b83f49fab10bc0d080a89fa70424352810a9fa30d841c04ef18366110c7784fcf818a111478c8ed51de13f362ff8fcb8bfa19ea7e4c10902161a941784fc787620a642d086428f8717d410e87c29f8b1edc4054fc38722105c2074fbd8bea1eda7ccc4171f313d6e2fd843d0caa3d6a7dccdbb083a10bc2d98f951b6d007600e82469c7f10c471f4f998b363cda7a6cf4d05e53ad6426874282270ec475a8e20821b044c008810c9ec73d8c1ce4f7f89e619ea7bec56304a616a4346881f0fc215e275ec36710250a063a68fa482e30a0401980cb02e236b402e83d91d49) (ReplayFast.packedGroup 6 0x1d46a181871a2a36e47ee8d7304ce38d410e87450f161f241198f8507393aee035809d030601d40b780d31cb52e2604e8075030e350a5c2c02b08560f0c7ac8ebb073d09d62c682968483038c7ae900b02f108de3518240829f00fc0a7816f99ca03de04e80750316350a04ecb87171603dc01d816f013a2e146168057017e396c04b83fb07fa106c80d8275010608dc14b4275970a30b40ac80f6846f09d4137823701c20c525c2cdb901ee00ec04e841b013e05bc7ee8d731712018c7f88da3170a3c9610e829107160f547da88531b6e36ec2fa842d1eda38c23dacf5f0f69391e1cf87cf0fa21e3c3a58235000e01ca5c4cff11b4600ac1c5809d01ee00ec6d6804f078636e420d8fdd013e35cc14882671c6a08743a287430e5e1e2c3e480d504660b948158110970b2e1426f8db6970b137404e816f01ee139468a81bb1eb905261a486db081d027603a8d4301ee063c68a84e5170a368c1c5816f013a10fc03181491b6e06642a483d510a60edc6dd8495085a17d47e28522970b03dc01d841901fa027607b816f007602746168057017e1d260ac8f4486971b7c30b41e18da60d2a04ecdb9170a36b40f08093013907865c2802b029236dc07b80751a8636b41e18f9308f6013c6dc841b071a063c68a81990a9200ec72b809b1ae60a4410e82671c6a1d143a4878b001a1e1411980d51e5207825c2cff11b451ce601d83e11fe506fe2b8882a82932e2c5c3816f029203dc7ab84431dea06fc05f8f4302b23cba0a4c16f205a05220e0ce47046905267f88da3185a36b41e1804f005603dc1c5816f0886063c68a84e500762e1c5c58db9013a0a4404982951ae638d410e82670e8a00343c587c9051e0354119839d1b760b9423d8f19021e056c0a4831503820ab405d409d883600ac07b838b031e3454272809d1ae638d410e829304ce1d143c5828f046a36ec2b88fa0813b106c07b838b031e345427280751a86163c04e874510060a3c6dd85fb1e4a185a147c4291f79027607b858f083600ec1e1804f00560e2c0c78d1509ca01d46a18b85171201cc0388261064e0994098824704363e846dd8429054217d43db87b30fc61f543e3879b0e720ec41cf839d051e03742b184810139407e3a580729e4b1b7c7924ff9837e02da7f8c0f71faf00ec20c814e9f7713bc2074f1180aa10ac05244a5894a0eda77dc02b073a3c44038434389c6138401583c3075e01c408b8fba82df3c8c0b7428b80ea350c0cb8efb1a2905be64a80f7007601d46a18ff11b460d0c0b78d15031e038c77d8ff91fae1d3c3a988030f0a0a2c6db854902ba0784788c47b1e150a2e07b816f1a2a3fe47eb874f100600ec0c7809f01c601d46a184f11eba05fc0de833f05160fdc2f785f51b7638ec0ac887f0216042423d850903ba3c44453428b8f2a0a441454ff981c6063c218842b085e36ec6d68db7072613c471d8f5d02fe180c0de83489faf3c1c77dc18f00ea350c0ca819f1eba13c46db416f80d60e2c07b80e900ea350c5c28b89032e3bec6db842f09ce15247eb874f0ea61dbc40187b70f0a3b040b7815d03c2078c06d80dd0d96120419181410ec617dc4194fd780ea350c0cb8efb1b6e1524273842f1fc2011c00280551ffa36b43b7880b07ae148c24a8fd7076d3bee03a8d43032e0e2c5c28b8909ca3fec6d6805508563bec23d80a51f1a1d3c00180dd0ede1f2440187b7074205bc284850d0d9615942aa8687109f20cc4274efb88560154272851100ea350c0cb838b01ee00ec5c28b89014a3e343a7875101aa002c00180db01ba1dbc3c587c910061edc3eb816f0d9605640878efb1f760efc7fc809302153fe607b81590bde36e47fc8fa10caa162c2c7861505e21b7c35f850b0a86136a7ddc39d073e0ebc1d884810ac638aa77dc03b01360a4401d8159021e0b946dc82951ae608cc1308e2987da022a1a1c0f7007601d47148c951fe2368c61680751a8601241a18db7085e067c7f0874f0ea21d1c3eb87530f0a139c3b7816f1d82036c06e8efb101a0e2c5c28b890f6e1b2c2a4901d0902148c24e87f70bee202277dc02b00ea350c1e183b100e201cc12981390f920e2c03a8d43170a2e243db839d073e1b2c2b3868d0cce1ee41a88efa868703dc01d8075068638a668a818f01a602621a1cc951fe2368c6168e291b5a128c03a8d43032e139421d838b06860ed42d98dbb08623eec7ac4343868638a603a8d43032e1444024802b07162e145c483c308563d643a787510ede1f243a387d700e20ebc1d8813109ca3e343db839d02de03743658567090238a2120c24105e1405e1f283f49fe303dc126c03b029f0f847f840fd891e405a07bc0fd049a2e2c5c38057006603dc1df80bf010e0ea46d1852d1b5a02140a78f43203611146dd8f571b6e109c1c58ce500ea350c2fa848302ba137c80f501b9dea0db477b4f578886070477a42298a4612541db40fd9e46325407b83bf049a0ea46d18ce500ea350c07e8dad00ba08a46db842f033e120c0ae854909be20043a687df0152148c15384951eae36ea789c43d1e2508a607e8dad1ff6093207ecc950752368c67280751a86015480d848320420ea46d18ce50906015401784f1206a212c3a780790f2a1f241148f6101aa002c07e8291012605fc19f829f050d03f62b883a91b46339424180f7077e))) (q (q (ReplayFast.packedGroup 6 0xb3287cc415019e026287bc415019e397287ac553089d43ce20586489c47062c71150f1867609f286bc04f078a435a877c43f00c621441db819521db125429150eb8abe117a189c31304f943a62ae845ea1af435c04650d185260de6014826708a21f9c3f687e90f161e8c3a382d300e601dc1bc8375000e012c0268133046608d4398873b8d1e1cea315c0630fda434440783f70c55439e21d8f72a1bb437405350e5892a0ef2871c03300ae021a870c0510336029286fc69902053bbe0078eeea1bb1d54407862e905f1e6c41743d388660f4c02e83b8a1b720443ab80a4a15f10cc85750d9884a012422690d7843601ca86ac05708cd38460198e10a1a7018c23347818aa23762051c19703c61e043bf876f0e9a02a405183f1000a05b2177c32f05dd166603188528b0f16642c3867aa1a310fc3f687e5101e1f7c2928521032a125405e83bd0532168431850cf8a8a4336210844e9bab11346ea8450a197108c2108dd2985b0ffc61650c9863e0baa863c2d706ae1ee2862c2532187158c2d550c1833e2e1a85fce57040a3f7282bc42b20ad42f632d841308c13cde2088f36a177108c22650b98be63eca853c58f08360a547d04fc780aa1d343e98fc7014d42062ac90809e930fa401980cd08663d2485350b789ca061c0b64f79806610647bc50b580560f1c1ce50b380ae02fc858cef72036410a114c4df0fbe1d342a48fe1033e011c11450578fa61d3402a903d014a125482b50af879e117a856c04f076142ae1ce88050a0d42a62c78610a14f10541e980cd08bd429606090a383662142418c393079220c2850c0631d770e4c41842f9863a3aea0a2c11d103104f60a282f902793f8e20a908480cb01947f1509f88320e9284ec07f0676059284dc433086a129a84cc8490d7505860b08070a12f0ea42275093879e424a84ac04f078601c2849c4a309a1424667282eaa11f1fac225508d86f6351a845c65308a13a8e1c98ea2a113094c7c1c5630489295e031843f076d295621e8f8294a7294c52a839b14ad421e35d87e1108142160198098a1070f1c2255081886a117a83fc4230ca2113283ec42b207941ee212844a9eb306847ac50798a5e0dc438150778d4e0cac08a8758970f01245c38072a0eb16cc32182af20e7018c42b5071878e00ac038506f884a029a836c02b00522da2835c7e50899396670b874d085e39623b9c7730fd541a621280a88157015421580aa8ad31a142b45067883e1132832c6b30d6218fa831c02920c30124039505f9faa417670a8ec0a0b72c847108bc2a0b3065424a8526a0af065429c50558066032c0425053a0560f04828d0230fcd413e272850aa09b137c21087b6a09701541d8504986da0ac2823c41501860262822c41508c10496092811f0109410e042808704ae058a820c43908bd40fe3788524a07b01541d74f7580723dd281dc3db007e0e927c8c4e51f2140e62848f910eef1ddc4035037873a201428450358836396a815c3c10481408602783ae9dff3b341ce475b8266061406b80f90eb61d3470b8efea017111477b500187ae022425d83b69fe70bac73981408c33173c12346118c22100430c4ff18d9a397e2958e5e9f97045c18e813f0ec61d943af8e710936198417441d5822a07540a14fc58d9e1b442074f8f801e00641254f85855a06c405d4f6d8782112a7b4c6850d750e0e10383829ebb018c21f80b89e9301741db84b501093d161b7863b05693ca6341813f1d0e1ae2792c6350e053c8e2088f489e27045475dc0f3027d36ee212844d0752029a6dcc5fb0c2936de36687009b5b196c6d1c41308b935ce2a284489043053c04647f98bde1b7c30a466390421fe42d486630935350e2038ecf0a6e0dc437f4d159ed220d21a1c04f09be0d0a672c7910f51325627c839c985b10343094171804e05c25c5c4f11713063c7ae41618436112a0a6c161029a0c525c3cf8f0e851fbe30c86130d9e3f2a2dbc443036602da1eccf8f0fc90ea63ab87ee851713943d987e48483154c225421b8e961fba06fc00d01be1cc20b7c21d0469053e3eb87e8825b13943db40f78e9a1e7204ec3931e2501d60a78c2d01ee017404e818300ea350c5c38b8b02de04b41fd83ff030e34540718f5d02fe0da41ec8839076e0ee409385b7062904b60b7814f185a00cc04e8183013202fc64a828b025a36e20dcc7951c6104b60a78c2d013a060c0198099017e325414f809f01ee01747ee8d73043a0f644298dbb08623fb409640f79e4603dc672814f185a36b410d83a91b46056464a842b00aa06e46b98031043a0a2c1c68033013a060c03a809f052202943a7829f0f2a003414380d502d60cfc7e48d1502fe05e41828301047313c40e5421b829e30b4019809d030602fc7918098837302740c18fdd1b71053e791814f1b4606e41e18dad07260efc75d8063106236dc21f83b90b6216dc04e818302de00ec04f8db91fba35cc111802301c63db468a41b99d763ca421f8063072602740c1816f0076027c0a78da31712345407182410372400426e821b1e4a35ca10dc14f1b462e2468a809d03063ca41c98ebb087e05bc071803b013e018c011821b052200ac11c8f21021211ec257839d077a1f3c2d98f449edb139c7924f5f8bf619127a2cdbb0e6e38c2794cdad013a060c0b7803b013e0a440a78da30056) (ReplayFast.packedGroup 6 0x1f2c3a587e90fb6370c8518e351b692ea621c8dc7016a352c0608ba587ce42f25c5c0b51a96033c76447dd89be10b43da47db88423cda3aec4a307aa2952363c063206113ae210914288cf01247f0417389be142a0adc3951e0902d63ae8ced0076056c6de84670e861d3405a8db502e613aa05ac4670e861d3405a815b1b7a10541f386251b9210a47208c9d01864102312c4371d71119e8b68dab016a056c6de802b08ce327402486250e9e1d443e487d70d8e36d41e1842b00e20e7481e812b08f612541f384d28d8f056c6de80b508660f3c76d462582b636f43ae8ced016a119c275cc9d00923f846e18b8b1e19119e20a84391e3902d62a1815b1b7a45b46d5838b174a2ea42ac8dc309be02d464e804921b610bc0cf8fe1092a1d3c3a987b7101a149423383c31b6a0efc21983b50b6617d46e4446789be10bc1c580491fc21d3c3db86c70ea21f5c3a387c921b600ac860839d073e01c4240847d0aca04c43ee87db0ffa208c24e90ad04a6189411e40b59b8645b46d5875d19da00ec0ad8dbd039a030c823818f1a3a06640b98db507860f9c4e1916d1b560f0c0618439082a118432c8dc9018600ec823818f08ce02d415089d288cf119c1b684eb038d05ce20a80c308720f3c03190d302e6214423083b904b60db431b82b08ebb056c6de916d1b561d741e18db51df6150c2ac8dc30906062c0ae88070f0e388c0ca819f193a030c4284efb82b636f48b68dab0eba0f0c6da8433077e3b6e6d68dc6909f1e14711475d82b636f43ae916d1b5600ac2ac8dc30906062c7c9475d82b636f43ae8415109e32741f39040909f45b48138daa8ebb45b46d580c3204e327227ec1851f29056e0e6916d1b56154c3b08ced109e060c0c38d1d02b61094210915482b7038c4278183007645b46d583c7088e00ac1c590830fce1f943f487c90e8e42d41cf8efb08f6120423e850509fa011c024804f02163c843d98c9d1b6a056c3ae85610aca2e945d4903107aa372456f90b9044a0bc2427c03b22da36ac1e3802b07162e945d48edb090211f48b787e70fca1fa440187c90fa61d1c1cf902f109e137c27283431b8634746da8fb5031e038c0238efa909f142c3d985650d86213a1a5c50b0bde0d2a8b8c2950c2d45be225902f884a108420f8c9d1b8640b46da4edb878e42d43e687cb0f321fa476d4edd87e2112a3b0c553078e00ac241813303163b743a58761205d45b61418dc6a2d70f847795169831e1d728b3c18d0aa6352a8b2c02904ce435a8b1cfc70e8508d6037800704693cde2a2844a8b2b0f742ca8f36a2c312a41da515f871a137c21387b29f57010c7d5515d807e455e20b83dd22ad456e2af8daca2b30a043f251578b1a0e9a847c50908421e64847514da29a39728aacc9d0eba370a1d1c58d0745454e0078830a2a310bc114514f826627d2022c41700892e2e0ca8197171634728a6c0c10322451c64e514b8f8e1f443e5874d0e961fa40538073057e11320e0c1c1073d451e708914b186938467088075039a451c1df803301963dac6d583c11b6a0174752514b9c2201d40e69147077e0f1c6d5803f0a7e45264158ef304e9451e6a58dc708363f7439a8d7b186a407e1338293009200a480f514587de04fa8a1c54d0895450602490daa07b0f0c81e50db833e10bc2a484df21b53dce2ac8f730b7e117289fc4a309a544f62128240a277128c52a50e98142370c89390e3885e029280fc0731c371d0c3a687450f2a386a760d01f0fa138461f38e1088c710d42314e11819e371c32d8e078abe1192323c183082a36d487b818d19da347406b86471b860a7c7604647886a43a20b1c0cd00660fac0b1808b0c8e02120b1c1631c22370c0958ba7175600cc0668fe307d6270464e8183008e01746da8e070b2e352a0b1c3eb019a00cc0b14e11819a0fac21a90bd1b8d058e043826102c5191e02e8db51c0e352c0238ba7175600cc06683eb1382327420a8e391b923844148826104f235ec15386471c7e370c3aa84350f46118432582cc9c0f2e9c5d58033019a3f8c1f589c1193a105471c8dc9030643dc0c68ced1a3a035c871855d1c0d438e71c8dc908be10d4703cdc3138f0a9c760416380662eac5d38163193a270602b8e07222643520b1c163082a38e413c8dc91af60a9c7f18183082a38447a490811b6a370c3238d4b21ee06346768d1d01ae3b02323c2a70522067c7f64163882a00cc5d58ba70116438c0438c9d00b6057c0b190811c72352c6e18dc9033e0a9c4e0836d138d190632384070c8144e607181789ecb0e4c0338f64a26f14640a251358d4a041480651338abe118a898c117027d44be3dd87a4a25b1a2c174512b865a0bc634f82f0a2530dbc3815127993a06846e1512586ce1912051c18701453fb62188fed0f85437621890dca2470ea47ea512187a2214a88fc05100a61d6288ece250285446e19982f29f8f10ac7e351198e0218fa741c6a5020e3a0a88bc009014d445643880229e0306ac0c68f010132005c1fd80b6a2270db48214125810e04947a15111819a384286dd0db0a4520463ab88109d8306847608e150155443e19d8314a21b21343f2510b859a0c841675109810a177c041510780c6008a882c0c92081440e3a6883aa203063c72d50ff85260b3287ec83b20d71d348354f59885e3d6287dc83b01ee)) (q (ReplayFast.packedGroup 6 0xf0c5df4b07878e0f0458347dd887e40ba3c7c77117a61ad435983bf00ae0eec1e08bc68eeb139485147718ee22f3c1e383c1161e2f0c02b839300663b823b8c7dd1d4e37c46ef83c3189908d609984fd0eea1dc43c78747046942c617280faa147061c284509f84f20fec849c2970135419e1bd854f03c5417613985b50bd53dbe26f85490316120c7b75041888640e2753c3c1078e1f746228df1817e00cc1df903907f6026c78a8279052d1f7603190411f6a10fc1df8063077216842cc8def07161f747538df28fbb37c42fa82a10fb941260c59048a097038c0c7810aa093120c0ae5041a0820f1c21f83bf00c60ee42d08599182e31547da86510bea31442118fa30fda203c81e504790a241247ae5041877e10fc81c503fa09a1f9a81ec2a10c5940e602b80bf006642c27fcc18f22710076008801c80bf017c7fc502f8d661ad403183bc8edb0fbc3b68f90a05705447974d3b9a76193469e50278846107c6ae500f8a8a3592214c429204130165fa8c0509fa312a800c4df0bea403a287c50b0a1e0fc41cd844a9fe70b8c16f817e9fdb0f042264fe58782419a7f1c5590a793dfe27a8f7e9f73015c06283f49f4715348664ecd873a3b342284f9587fe103430b4f938fce433a7c6c6d31cf93e2e22181b301753e1600a802104853dce1fd84070c2d3da61968ea09e9f10b47a749d987d642f24e7c1471e5d18764e7862913b10fce1f9861c838300c40e04f61879e3dca7a6c31d1fe5160e1f085829e6f00ac7d14f29830e3e32791c42b1f15386e1498e1a9e3f0aa47f64f1d885e4302789c41f20553c3602e90009e130cac7944f05863a3c4a4e1c02913853c06215903c9dfb1a0435d475b8ab2424a237c0270eb50e0e1968382871f0e3c2374efb805e3d8276fc0c11e013b6e215904a9d731a148644eb3863e3da2752c4451f093a7e2768fb881fb010c07e4e9b83123c7a720c0c721a9372601f909e82a710640a94dc38d3e040a146c2d705b217d41464d7b9af611326dec72f0e8601ca6dac3bf20fd36ae7a680129af73b341cf4d4b87a210cc85e4d1d86f60b3a313c2790115148e26f85228c3b137c2a2861d0c4e3aca676c7330ea132762a3903e8e9300d43a44c359d3618fa5d5c551089d14fe01f853e974f0f7c79149c385b20b5476f49c1809e41c2429d05104811dce20f83c52159191e0c58fe48a5b17ec32143f5806a3bf21d9c5a1076614e21f1c057018a3a920b1c163016a0fb461a416382c60f8c68e80b5186a00cc5d58ba70a5a0fd46de8415210227048938647038a270a323cba717560fd46de852d016a30d40198eb9138232747a4864687eb14b40b183e31a3a02d461a803317562e9c3b98c9d07ea06540cb91271a96156c0af82170116021419a8f4b06c20a7c4e947738a5a058c1f18d1d016a30d40198bab174e015c042815f02b2352c67690b30886370c275877309f90fd605a8c35006614b40b189c307c6028442983f51b69214e02e8ffb010a057c0e243f5884a02840b189c3016a30d402a80a50e9e1d443a687c90fae1f941d8844d0b42192c6e38e5707ea35ec6d58031073e0a7c2b889d31d3e179a296c0b5186a032c0668d4b00ea154c05a8c35019a01d405f8c9d084a0f8c68e80cb1a96065c0b1916f0fca1d343ef80a50152011c02a82a71b6a37247fd843d1b860edc27390ec82c70f8c68e80b5186a00cc0b180750a5a032c05f8d4b193a065c4298dab0832427c42c847b19da061c27285532071214e21280b5186a0f046da805d1ff6214c77d8dc31b920a9c32890971fa914b60b1807507c6347405a8c3500662e9c7208d4b1db636ac1e08db500ba3fec29688530e92370c64e8dc919da061406b82a720bd3b6e20c885903263daa720c16300ea02d461a803302be022c042827900ba36d41e08dab07ea384614b8e509753016484d84d887c7371c05a8c351e0a36d41f18f491b790f8e7828db507c63274708818d1a9602d461a842522ce390476d819f17513c161f18c9d1c2206346a5842b02c601d48868e4082c702d40b18c349c8343d472086511b91384605a8c351d72384403a4efb816a30d42a68edb9ff6370a764ce3f000e38c275cc0cd1fc5384605a8c3507c632747088d4b006610946e38fdd1db235ec148821d053e3b243ca87c3050e372419f8e410fca1d340548195033e3c246e14e41816a30d412083bf1c8236d41fa8eb89d9310943a787e7109643d46da86511c82372275cd02b1b55390605a84e918692ea65d484df084a1f9c3f2874d0fbe029405485230a4a011c0048055092a41346da8627076e10f46e44ba9884a02d461a83bf08961f943a680a500aa0f5c6da43e387c602d461a80bf210a106c6e343e3816a30d45d48ef5006602fc7808057174e2eac77b9113077e352c7f58dc30306063c6768fe507c636aa5d4c0b5186a3fac6e18439087e111403a8db51b920e3426f8651219e0a3c3f34b8b82f6101405b40b5816a352c6e3841b229a33b45d48c9d0092451c0c1818d1a3a035c5c58dc320ba43a25c5ce411b7a02d46a584350aba2e2a720c0b51a96371c20d914d19da2ea464e9147031a347406b84e5030601248b68dab090600ac1c590b5084a1f1c3d98e170e5e0a1478f4ba9816a352c6e3841b229a33b48b68dab0906030472b8d7b175201d41e390b50fa2) (ReplayFast.packedGroup 6 0x4fa784c55b227d3bfe56e872315913be60cb90b69dc73b6c83e8f111c42095411e8e79226d3b7e1b286448eef0b8c3bb4ed587d21182768c6b30d5e17aa766c2dd05c2090a74fc443037602da715c3e92101378671086211db518f616e863c989f0f4422e4c49989237841e18c4e98930f041e38c489c0f13dc2074bbd977a0f0c58443bb80ba0eea6f5c1b50a71362e37890dc9ae73e041f74d6b89be141a5e3c3d11fbd2f161f38e06978313d433d4b8b9dfe11322c9c5930d3e004a5b7c48317f505ce2a481729697056476b40ed81da01c20f3c37b03cd277e1cb82210045153e2a7837b03c91f7619586ba8eef0b740874749a026043a31ec32d06290d9e35f84d886833d7412f90468023004476f428b82aa0644084404d809a01d2030c63b0c7a1792026c04d00c20a2c0078033007600441e380c10b6e0f046038c4517f2314442881950a8a0bb63ee87771f210a2e1e3828b077e0f8c1e080c1188a018c4288f5d0e9206c41a0428b878e0f041df8bc100660f8a030c04d00c22dba0d9c3ef100a1f720d5c495032a148a030c2ed20e6018406082ed0076003c2db81b3051500460078011018206ac0c68b8a851734046fa8233a0a241fa030c2ed0182018483981b3884211343f287df0a8a08cc03181b28467108422687e5071640041198de8836710fc4288f5d208e065412f90e50a450186176802b07163b7c1459073018206cc852855b0b6e3e2c808804700c20ac422683610fd2085c3a38ef8851737d4695842320fe17d414542ed81821114176800f007a00ec2db80b90532277c3298df70fb61f9c3f487c90e8e0fbc363836693bf186c11989df217a151481e829319b5277e015823321d2108422687e70fda1f943e487a30fa642d41cf82cd0d1a435486647dd89ca120c0c4850885db0bb4333c65302c50bb6222861b005603041198bc5217a10842a286671d9a40f43f687e50fd211ec3d187df0e8e1f7405c82ed0532099c87f47dd802e011c031807119f204ac0c8810a85db11ec26f8edf088a030405b81951696148c3ee82ed1b151f7624a8445016e065429280b91e323a940e687dd21de0ef40a6863713da26e40fd84c9022e277c4f887131e110bb60608f191d4a2f1c67c814d1daa0644176810c978b42946d842338056435c046826704652dbe5b7804c97831b1c6224b73854217d410e8f7096972d2c771876d1cba2d025b7cc31151700cc1f683e293873d0c0a5808a90af1edc41447ff906a2a2c8a247718ffe1dac8a24131809e00ac09880728e9310fc42b4131a0420ec44e08117026117c62f890b88ccf10846b945278d5e136227ec3610561013602680748943066478b84fc86f3120423e8e2a85cb1ff424d42d3805604cc1f78483031640ca152c3650e05039624580e4809b1d243b8804c853b151481f84488537128433d4233809e107c01587e70fca1fa43e487d30e8e42d41cf90ad1efa01ca026c04d1a8d03960728e9e8273194c6b5404d98620a740264131903239e441a404d809a41fc2758131075643a4026902d02633b443298f131bd5013601587e70fda1f943f487c90f461f7c3a390b5054a018c026826700ee01cc0958133000e00140988651205a04e43b7878b08f60eac874829304660b940868f2103063ff468c4139a062341a098c3ab0f2a1e2c81682670526270c71882d321d2074c0ee842106f21aa43568526809b018c3f387c9216a00ac1cf868d071611f48168d97009a19448188d9a809b2dcc5b787e90e8e1f943f687a30fce400482690d50bee17e403b80730cce202409c8131009a0a6c3dc42a58fd21d1c1528e350aa63cf45e28bc121a10a9601587e70f920e7c85a868d0fd21d1c3f287d316de2dcc6c582a5218143a685e8df4a1ab099c3638d9aa19b099c1328d8b1686107c856436799b638d467c429d98620a741b3907f09d637d478990cc86cf1f941b38dc5071640046df43678ec21f9c01e8dc519d2108c112838b172a2e642fa82a50f6e36c426e84e506ce3462869c43f07aa1e3c2d083b8a19b40b46f450738ca619446fd429d98620a7486686531e2641ca866c65321990a7676887e70f9242d4015839f0d1a1fa43a387e50fa6186c11290c1053943363f387c9216a00ac1cf868d0fd21d1c3f287d30c36089486090738d8e37aa14ecdb100c641ca14dc29b053943262fb85f91f65430620f804f215a01cc1328b42a17b1b1c6f15073a06236c2076c0ed0e5d400e40b85789c13063c8014e019046211237ac43f20e5169640e8e08854b00ac83f87e70f920e7c1ce868d0fd21d1c3f287d30fda203c3288423138242b481085a30b4a15e409c813108d6205440d87b921721d7c41982a50c5e1bd424d4df18d1a2d0e700823d103a20523a4cdf117a637c43b887dd178e2d7405f8057083e214c3a48b42a14702fc02b87489daf00dc1f68ed6a13f0fb413c8f14a07b00bc2418ecc9be31dc401980bf07da3c5484f8df0a05f0fb481c50118846107c6f44f65889a3a9e77582cc9be300cc05f8057207221ac7704d1d8ca634725dfc7e716171e541bac21d202104961f6812485a316843c7429d86ea0b4214dc29b053a1cc2544c3ed1cc5051e16182bb151104a60a380e102512c1e407878e86cf06ec07181811e663d941b382b08f1f17d481e47718ee21e3c3ee8b071616)))) (q (q (q (ReplayFast.packedGroup 6 0x1fce0658f6a8f83045486390988f6b03bc75c42e785ce339413647a1863a03cc175479f8d56158c68a47938f261e7c566871715d11e7e38a872d15b51e4e39487270e1e2b42090c11f024202da382c6511c7e0ea4228461d81720db405b45eb83221cd228ece510a7e14560c880d288c7105423141e78aaa079a289c04921c511ce4108772882f05340da847310590b861af86dc85bf018c21f83b882db1dbc0b6428b8832397203ec07d21822dea0e1c2670515059601a8e48814f13c416f82e3038501f620b807d014e0594047c58f05c20b7472b82951fba023c125428b8092386c8304165851605920b5c3d50a25059632581650ca6194433b830717ae17ec21e85b30eba44620b2c16502d614541e386531c6a40945a345158ca62de2289c5b30bd5029e053828b804a0b74171803b0515126620d80c11cb908ce14a8242800f0b343cf87a10f461e543a387ed00e611340038e18814f01f43c980a70ed208cc1848793060e0ac403e80a70ed21fcc012867705ba03047c587050f8211343f387e50fd21f243e98747073a2bf45c084990ee6270459880f30c39029e0128309014e030482340a7871608cc1df83c716262bcc05684230bea147422780a70f6e1ed43a788290b4202a431790e70a362c32053c5f5014e1d54407878f0c5e16842898852814f029c05480470a2a414a28ec5f50fce1fb43f287b7101e1d343c7862f0152168428e8853a1ce2c32119c85315ea08cc58948539392214c59249c9884642ec3f387e50f921d347aa83ef162d1f3e1e3915920fd1e4e03e87f3082e1e4c3e74853884a012487e47f3805600bc57a47cf80fa1da45c0861b00fa2bf424cc41f1fda1f9c3e4839d073e1a343f487470fca1f4c1c58025039a013c86b8773204227041938131106a094c24c882516861cf411380ed027d1e4e21e85fb06120c1c32a90748a5b0b841718393220d01f620b80250196106c03e8e5d17020f045458b1f0a5a1d3c425452d8f920fbc5984417a182009422382dd05c62ed420b8b0f009a2c84019807d17860f0414f905b0e9e1f241f78b410322392220bd0c1176a00ac1e3844705c20b740268b21084a012414f80a70e9e1d443e48747073e41842b8826104ce3d045b843f188320634842437f882e16347df41c3835a06020dcc21d052619441338e31054205e63c982cc82d7194c5e540ad854202b207bceeb1a3902d601590128163105c2c6860e815f03dc16540ad853e2c9203dc553005e214c24183f1206d0096056802500f62d9c01982e105ba0a542c7824a815b111c860802500f602b403e8bc3176a2c8420f884b0e9a1f947f6865317a902b605f90d51cae2d9a03dc02500fa00cc8608b7b00f6015c05f8ee117020f041f6886a80f743040128b7b00fa01ec5aa8b19083e212c3a687e51fda194c5b1407b86120c1c15790c1004a2dec0188293043a01f458f829f015a02bc04988f100f62e041e08a98815f0c1c185823903860b7c5c08b49032e3c8c534816b144502b65c083c101230fb44e94025a1ba009457e830705fe0dfc184827d16a22d9c13389c906f602d203bc60d0b3d009657e844701a60094049809100ee2d2422390c121ba034c012809301222d9c133906d05fe0c2413e830705c20b8c1bf80ad1142008c03180af146628dc5c082c121ad02b60c38b5080ef0b7c17181791fe602b42048ee0804b111c06990dd05c20b8c0128077004602bc0588b6721824374872841b05c20b8c03b8023008e018c0dc906d175a0bfc184827d04ce01cc3a287470f161fa41498a8105c20b8c87280770046018c860841b02de0a842b88fa117762d7c7898bc883732eb417f830904fa2bec5808b05043a0a4c0dc81c1150215c41508fa1162506e657d8293043a107c296864b0caa3fb45bb81b90fcd14b6149821d083e00c416e852d073e15c41178fa10fe62a72296c7cf0f8e1cdc3e98e3107622c4c2d0852c80ef0bfc18490dd04fa430416e8393175a01dc57d829311a623dc7fe85d1120205963298b1480ef01dc1498b6680ef234c1338b66804b009401d808f15fa2d4486090dd166a01dc1338a0680ef430486e8b35078e0c2c17f8165061209f403b8a078ec22caa03bc30705fe0b7403b8293146207641c38a8280ef281c504807704623d4259ac30b05fe0594184827d16a62da45808b3504ce4342872d0c121c94376860844705c20b7401e90e901a643b4125858f21b943b614a90d4a1d3395c5cb50e5888e435286ec44701a643560268bb4a1a3062c8a750cd878a05c2860c283172d2dde589826716ed42f61df8ef2a173123c6e4407d806601f211cc30706160b7c171817904723fca85bc0a50e9a1f9489e4bad8ed22c041e28bac8ed30f1c3b450738dbe142a829cfb5161940fe20f90529eef1584269407d85c20b8c1c98f7680f701ec03e8ee0a07b035c79447f38ca22c4a243c8330fe6121a819c6a30cf53eae2cd8faaa06314f42548540a027013c1e087e70fca1fa43e487d30e8e0e7c3b980730ae2168413085e48747105c1f083a2a02304641bc4ffd91e608bc47e405f8886017a74ec11f1f91273e3368e9c82af273c0ab4fdf8bf21eca707c1971c1e42da7c0c41f1ed9313e2198c4e9efb1a4c3744f0987aa3c227b8c1630aae152c6a24f3d87ce10d42ac8dac93c715844f14f178ed6) (ReplayFast.packedGroup 6 0xf242ad84a31062439c41583a500ce15ac24684170b821362167c131033a454c6d34131833a369c167834306fa04c464c437d833a369c6d882cf083221647bc847b06fa351c2a983d919d2062c244848d07222e6c5cb8055203a001c7f78dc508c3107c5048eae87b333a46a3818b1a32064c2728f6b0a1202fc4008c990e9a27021bec34301963842167cdb1186206746d3841907c209347798ce91aee009c57a41d78e9a1f4c771419d888e075c0ce8c3083af0b3c0eb8db0859f0b3c168cffb000d0b3e223804d19320df43f2874d0fce1f2421282cf1a8e067c78342cf85a20b3c1f78ce886fb1f6c168c3c11b623fec00384e91b8a111c0268c99084a19441688d47033e3e8c1d48f7a85a30f046d8805d077e057c82a42cf859e0f046d880cb1ea5075e223804d03ae3262167c5eb07fe0df43f282d10e9a3464167819517110df6223804d03863262168c0cb03220544223804d19321f943a682cf032a0684109855b000d0b3e0658447009a32647888f531b610a26212804907b2420a122c519000d044e322863f0532168408941d787820154212883b0e9a1f9422686531b8d067603a804d193210941e3851d026b012421291030fc904962ae8462801310bc3a687b300123f8207cc0c51ee901e616882de800f001c5c7803300f2325c05f80f9202a36ba07cc00700f2325c0928dbf017e00cc20d809b054217d41488e571aea087414487370fda118403a84230ca2405c7f68da480f336fc2308075024a0a9c32880790522108c5c68b91052a35d42fa8f1f0f861cdc72687950eaa1fb43ce88291c7e113c167910b0c5e075c38c8353223e0df203cc007006636fc20d8ed90136032c6a28125000e118403a86510306108c87a87e70fca200c03c876f0f921d348708e0f1c7e3dec7578d17008e00040028053033a36bc0c78ce7026a35d423f8da5090603e40958ed6826b118403a8553000e2e345c88135202e369209ac4831df6142407c85750ae61384271813504891216065815f07da189a1f2c261008e43ea1a1c3e51de506fe02680bf1cad04960928b0f1b8105c63f38a070fc904960928d74826302fc70841259b8236fc003846100ea106c0988da5071600c40928c9709d236bc02a83c102e235142f58a2319ce345c1f780d7090905c62308075024a325c21281311b4a001c2748daf221a3db40e68f70824b001c0198b93171e02fc02b8f89088a18740924131a02e001e2308075185e001c6df81bf192e03046a2859b0d8e36bc027841f04821fa43a3817119ce04c46d283431aea2c66014826700e50d0e20d8faa8263118403a86c71b5e107c2cd8007037e325c0608d4504821fa43a387e50fa61f9c3e48c2f071a2e345c8802b073a0e7c1a1828f02611b1e1c981bf192e10fc6df841b1632103c26e846100ea0dfc6d2838b0b361b1c6e0842320fe3ef43f34b199b7e118403a81bf192e018c2cd85fb1b82108c83f86510fda203c869459b9b7e30bc2308075078a0f1c6d78da506ff00fc1bf451d95aa112a0e1cad520f506fe0508dbf185e118458c8da5037e00a40138d7519ce0a5428e41bf88c201d42128c2f0092001c41d87510e8e1d3c3c580791632369405080d31b7e05bc6ba82950b3601147ee90bd0a3a11ec0c1818d00e6339c68b826101ae42c4009416f8386099c14983bf037e05ba58ccc2f0056118403a83c70142001c0698049084a36fc0e1883b1aea1d3c7ee87c903220e742418ce6962f099c8314b15855236ea578c6030b05001e6df8c2f15e236940038daf162a395c6ba4b1588c201d40158af584ce199c86b4007985e2bc46d2846100ea199c015846100ea0f1c23080751cae35d413390d9192e3d7414c8293000d2bc672883e12291058620f83c502c12aae14a861288c3118432d8dbe88c30f9c20a8af115ea370423080cf0186351464b82a702c60e14327837b05662aaa589c0cd1da92bd657a8d75161f429c6df4afd986a0aba57acaf1082a2bd46e086591b7e27648ae85fb185e369457e80c3192e2c046d78b0d8b663f64582c63f186a3cc2580ce350786458a57ecaf51b8210541f38e3895eb36fc1498af113b230bc1338af5192e2bee0618ba495eb0a9c7d287550f460b34327816293b303344ec4af1971a2e4420e8439086e10cc64b8dc11b5e3abc3a787510eae1e543e487470fae2bc46d28af3185e44441488af50f8635d257acb91171a107421b8dc1086636bc21c8c971d5e1d5c3a787c90ea21d1c3eb8af11b4a2bcc61780cd1cae36fa579c38d00560f0c1ce839f1c6a0d0c23e84810be21f8a578c03f22ae36fa576c37b02c5123e1f48e1e8087010c2474a31882228c21eec3dd0c492b6e1e8862495b310c47bd4ad58aa2058a3f8c0390fe12b3e31d8fb6953b0d841b6821695332b3c5768a9915392b3e38787170e122b6254cc7290e262a6254ec70f0e0e2b5254cc71f15e12a0e3838711159d29a620d8a22815f0a7c057883a891f0f6c2474a378316165a518c3db21d5201e0d08f911c2a3c42247c48f1e751e1e0cf854509be142440088070f321d343c387eb0152078c16090ce9447063439a40ed804e03b2504c6510e9a1f9487a4a078ede1d34707485580ae3a7a361cf9f1f8515962b286c31f651b8e42a86e293931944211844e9383065c788485383221fca410c29316e5)) (q (ReplayFast.packedGroup 6 0x427403f8312851703041454a0782be38a24fdc55f00e9278680b829693bb057c02e83d720a9271e31d82b0938b062c80e488f8826196c754484f852a091a3b8c7c707dd058620f802b0786013c7c081610fce1f943f487c90fa61d1c1ce902100e611f408b83270ee2126a1b3c0cf1cad044e02a842b022505360a68366905300cc05f809a8c3b067c56c4121888a015c78c8085010e1874090910e901710943e387cb0e9a1f4c3f48f1120fa1464225423b847611fa3f9c6d50df91fc61c590008f43195c6d14679888a392a2b7cfb5000d02ae0558e13050d088e33486730b3d071e01082230cf219cc2b78e06823f047c29781c68eb70e4c219840e8d8f0eb4623462b861a0c0413e4627a14e34f209ac0290269166e20a859a829313c45c48e09037a05222cdc0cd1c550396251843b02aa156c07283d51f6a3c2487384d9092216c435f867b00ca13bc6f545999e220ea47c042df817e0b7a2c8c28f0fcd160e1ef84d48aeb0f9c70f43df81263fd4086403987be00e45d3456b850a3a6a270c03f09c2106422084ea8abb10347e3452d8cb62f1228ec3ff09d70e447dd858289c31004578403981a200e479d84890abe057c518808b0fe2175c5d444d189ea13cc2c8447f865e0bc2237c23b1fe9101e20284070db9118e27583a91fc1105e1c6804f078a36f21f9cfe107523e8a1f8c0bf21090f6601482671c650f3620a8b1286fb1c4c54142df8a5a4052167c659178d0a3e1c6828e824b033c09242ad81860132140c0cb07e107a634887a082530164094419d818a40aa064c02516ad02ee03e8bce803310b43154009801201d400c80c90176157c20a9104819300241f38074818f1b5420740bb818e37140048075003210e420a80c308be42040038163070a1bc484689e120f244a405d40c78032002403a8b9b172e0324618805707d2390406382ad0066410a064c00900ea00641f385990cb236c40ce862508ca10440648da71a8e0f0c0b183850dd6155477f8ade833b002403a801907ce16646d8855f02c60e14846819d1b4e0f0c06189dc833b002403a801907ce10440618e388033002403a83e7003103f6558912915c903e6068815f07a6022c2e4846480330064004841500e900660048075193200646d8819d18620334842818301fa001c0f48ce90502351c0cf8f110ea61e1407c4281801201d40ce8c31019a42140c180fd000e157c511845f1a3210dc06b89c71b8907a60048075193200646d8819d18620334842818301fa001c2f591011a8e34640cf8e590efe03e20cec0fd000e01542158b99172a06746d3802b078607a46a38fe11e3a1d3c3a887570f921d1c3eb83b104a6099c5798229873a0e7c100c481168507a60ce8da70786002403a855f019e43dc22f8ce9086e37141f782810f8d067607e8007001201d40218ce9007e01544038d1902de351c0998a3682df063487c4135909638f40b740fd801201d45cd8b972102033c0668d47186203f46d38391008620ac6e48ce90d4211ec244802708de34647f78dc5026a3aba07ec00900ea42040668c310786002403a9081019e351c2ac8163070a42342aa8ac88033326400480751e9230c407e8da7033a001c2ac8ebb0946439c627800f003207a489d8dc5040204ac78742019f4a1d443a3800900ea156462784a3005601242198f610b8a389c2e4913500de09241338d7683d3439c00480750b8a1d6a0cec00900ea3d246188c99009210cc0ce8c4f08be033c6a381e921b612541da85c509a107a600480750866067422f80cf1a8e3d2461880fd1b4e11ec0248fe10e9e200c217838b001201d4219839317362e5c26f90db0a9241243db8509092a33a42f78187076a1244245840f1a3216c45e0419d885e002403a8f491862012421985430abe351c0b186eb070a137c86d819f04523f8424a877f0ea60edc711854f20ce203400b800f19d204ac0c185251cb6042c377845b097e2a6207ec0fd1b8a002403a8f491862010c67480271f4a04d63a7878b02de16546bb413181ae062482f40fd972e2e6c00480751056372407e80070912123404e81350ad604c209ac00900ea20ac6e480fd000e3d24618804908660ed48b0849508be436c0678d468263002403a804319d22e6c5cb8f9d09ea346406b8189053e417a07ec4331ec103e68338162801304c409a8c311ff6001c26f8421033a369c1e6803901f2351c20c8dc901fa11ec674818b02ba20043a681e9087a10fc6e28c99033e00241f980a883d3351c5cd8b97216608a464c413581f2351c098819d1b4e0e445cd8b97079204d464c843f2142295c16f80070842153426f84191056372407e856b08f612bc2548f9d19d2062c099815d13f6223c40081930f6613d47fb4135833a369c20c8131033a369c07c8d470aa607a400382cf094610ec02481351b8a0e445cd8b9701fa160c67484ef081e1b54154854120de0654427875283d301240cf8fe10ea61e147118ce9083203f209ac3c90eba2954003849521b503e607c8c310402326409a837d03d2001a100c19d1b4e10641be80070a8a137c21081310022030468c8e5d10a233a40ca8f910ede0f2440590ee83d3199c86740f986fa001c2a28131033a369c1e6805d000e106451187f30196415407c8d1903d2080464c81a113890df61678131033a369c5cd8b970832) (ReplayFast.packedGroup 6 0x1b5c334867506ca3a2c74c8ebf070a08240fb8ed307020c5c182820f1d96046c22982a50c72025423844538d82073428886f9019e1aac32e860708a628e45168a5d149227fc129822f0ac61a3c44a881b0af1114e35a8a7f168228740bec1150ef9046e23283651d323a2c1c083030eca19cc36b86d5145e1b3436086691d7e0e1410481f7062e0c141078ecb06e6134c152811b08aa289208dc5111da605f40e6860b08a614cc221865d056e181c2f483bf0afe15ec0b1811b14061c74502411b80ea05a43be8d1b18d61ad408d87048d6b058c2a880748af727d44fe857b13ed15fe16b86ab0afe1b9c35a8357022a22c4736883f0d763acc3408a449163094c12a8a32912b045486346e78d5628fc5148a4304aa2d5441f8eb28aff1b9c3d6857f14da22c453d457f8cbe15fa373c2fb04a6095450a8a868c171444355840f003e00540848a590dce182c12988a10cbe235a373c89b13de21fa305c60b113e197c45f460b822a1eb486389e92131134e36a86d70cd219d431c80950df211c62078ea3003e0054253810914b21352232c3651d160e0418187650ce61b5c36a8a2f1d7e0e1410483171d96119431c8095112a103a232c3651d163b2c74c8ebf070a0734107820903ee0e0418b8ed306061d9433986d70daa28bc23286e70d9a0a9428884590c162254207853308860adc269847114be287c57088b181de3f2a269ca6f09a62a32238c16308e2286c38e8a2088e311c438e865f14c111c653e8a95155e11c452d48959162269444a865f1259116632e84590bd128be31a8f250b7a0e4c21d840f178e2896305865c942f2a6450b4a1581de283e7598e87027d28065358a75144a197c500481180622e2a3b2c3650dfe195400446e78c0e002235aca99145d197e34280ef1d5a3aca2bfca9914e115ee1178e7e89a72a8455d8a47141e11c612887ac88cb119455b8a15158629345478abd022a1a140778b99027e1c743b28ac51ce21b3437382eb045e2b02232ced314e5097e31f825f0c89117e408852482e310940b8844e853717ec32a863e842f136c26986bd053503e67d282a708624062068c57b0cbe15fa01cc3e902be03442af8527011611945bc80391c9e03e410b8f4b20a903e62af83e901f10f4e18e8fac8073157c1f480d108ca057c0458ec701a2157c1f4815f0a4e022c2328b79007219b40938f43024e06d425385c907a500e6093855f07d203442328b7902be022c29380390bba136c238845f094e124c0da80350109117e0688f530925085e2af845f08ca0c3c10b83651d8e1ad423885dd09b51ad6253909b0a79149e35a852688bf10141ff845e9a2f448c86747eb901a1faa68acd250786349a575c6b50d660ed2574c65b08660f446d14ad195d22bac38f8ad099d3104c71b4ce7860a0c040e54ce58b4a08f264cc4cd0111325e264894897030a547fa8ed31702255a623c3c70056391a618c62b1e7d30be34f82f297af107c1e282408f7f0954314823c8efb0d5c76181a70efa1efa1ddc6f11e9e18c41fb85a10a4212541dd4bd5884a42da5e7c7cd0f961e643f48edd0a0d1fe640187b70ff2142a5e5c54509be423a3f5c7eb0fb52f0622080068abb11043e3855d178114c6024842500560f1c8a5447588ea14c427b4bc98d8a0d125e3c43508aa103a5e1c0b31d09139e7ac81a109ce035c0b6c16d0e9d2f061e087c70f96415c3f485431f012eee1ed8f988acb1a1c2b24bb5885e0a9c37886308b77104c72143b980ce16ec1dc4bad8cae19125d4d07f16861dca5d3c65121ae41fc13087e7048e1e548034ba58fda203c03cc3d500f105e60bc837488930f04211865100620e2c1ba88210f2e1cdc3e587ed073a13e42244b778ca22dda5cdc6250b6645821f5c3eb019a105471c4b9981de04fc7438568972f0c9434181d31e0a39cc75848098d0611ac404412386da048a5cac3330d3236ac7fa4b9389de14da0a1c117028504ee036813a97231a6488d457d84621a340f4857d102e1ea24e1c11708d603cc24e8e75028109ce347822f212209b20a5c4230c9a2eaa042c08500b601644e14085810a021c139814a971f0f0c8564b8d886a3ce25c4c1fb016d2e06383895a96f32dcc32d800885c71824383895882cb0b74171816496ef015421582a721f52dce03e807496a30dec5a84b7190fa2d9e389887896c7384c8374b5f8f2a3e1a5abc42521f514d629a8371024e1c0433a84a696ab0d6c08a8e6c969315442aa8d4e968f190c37f4b41957e05a453f4a59872a0e442494407880e14da4f4c9e90cfe296259ac3290d752cc636b8e44843f00dc10f4b2b853e028a592c2931b252c86019809684df210435d421f84de087a589c0331db12c3e1b0838695eb0ff42058616868b0d5c1a24af1915e008a531c40321e527a6341868914c526f6194825104d926ee19889bb1b860bc47ee86ea937727a41c281ff041244d44dd838503fe082410689bc95cb01d44dfcc29078a36824dec9bd09fe26fa4f4c9e915bf08341c24ab18836183a4f4c9e907090ab615680d293d734440c38d3e93d344d410481551d1e060c4f489ea95331c740b1421f843e091a541c18718d528c635786b30bd128262c785ec8c7b1ac41b2863c93df1414281897093d3141428189e893d726fc4f5850113dd188619487f4867718845a143138676))) (q (q (ReplayFast.packedGroup 6 0x252414d8953129e187c2598dcd075a2532171c30d0186236c11d89230c1a2544347808f072e0e441c986b11c0a0dbc36689531b6e158c2bb87e110823acc4ab869302b60b0679e8a5c8187023c1868163058218540618a1b0caa174c2ef85c9144a28a4409895705c625444ac834d22521a1c2b1871d118214442bb894f102a14ac3af894d075a047424f481382c60c3416080c3140218544098623114326cc38689b09027023c1608163061a030c50d8655149118661c883931b410b06047830d02c60e5c1c988db11da28b451f87230e4a381447488e311ce19542ed85cf20f244a446e88e51176144429586870ac623842bb83ad023a20543af849e811f0c340b183910036100c04788db11aa0b044768a3f0e461c9447488e30caa41e440942c1861a023c46d88d50c320b04474461982c60c3404788a10722008400a86090c3219c446948a191aa236c1c8801b080628b4475872b0e261ca447188ef11d2387432a8813817a28ba171c957140a256c17189548c471c7c38989b50c1226ba305c37105690da60b18a510e3e1c3483c89b2869b058c4ac89570e0e1c744ad9079129d023e18681630722100c1c9808f1142030c50d86b90cb6177c5178a251dee2b92061c40b07fa17742eb860e811f058c04783fd0036100c0618813069a0da431580bd13b2288c1c883931b4219c469f807519220dec30540c3811e058c18683fd0722005431180c30136027c0f586711a7e0dec47a40c38c12058c1c888bd12aa2434329829f00ea21a40618c90917b058c1c8837b1a7e22f448d829f10ee030464848bd82c61cb432982c113f62452311c4090722006c201801f030202f43118c911a220a7c48588bd02d2228c04988628c470e443118671852635ba311c39111e20a7c648408f811e163c20583fd0042005414a91711f1a092a047c27704e209e42c7816307fa0e4401080150036100c311829513d2026c04f808f04961a7c1798191169239f40698671017a40142b088fb122a09fc49e473586f634fa311c58f08160ff48b8430d881610241fe83950c460cd41868381070a0c44183836506be1b742c0860f0bbe45c41fe801b0c561cd40ff90549143102c1fe84030caa190c2e1860e8c2b102c1fe86150ba62bd2186c623066a0c341c047a988160ff42ee85d70c250c3600d8403061a0d841b2836306be02f41c287a911420cd418683850036221c13e47a98722195430485c90f5223fc4838a4311e11ea619a87a911b2080c7ee48d990c609fc43347a987fa00547d3827c8c470e5c1c988d90c4619541c0830d0b7a2912311ca5b11de23641c8801b080623a41c0836106c63d7c46a80bd0c461ea252ec07d175d296e46c8e8c948f0a4c46948d991b2058c180833911d60e1452388e90e1e1c9c47788e30ab636da523c3fd002a195430482b511de1c4404d820f11c523660b18397072623b4523865514b623ac383871d11de238c1b286ff20f21b6445d88d905ae3a341818317066e0cb42de888111ae239c759883f060a0ac446a4a5b82c6291c2e28339148a0e02523c8ed11d21c6c384872111d623bc4718339148e39ea528c71f0e4a264a527c8990e3e2222526c01b080602e40fb80bc9497247c4908707123929261b78f1a948f083c4304a4591ce0e4400d840306c20d941b188d511de298c05e8a438c521ea2520c3031ca928fe476870d11dd095e12b8b46947715643804a398d621b340ad4a358816100c3b28335161e1922519c0f319a928be15087a88d731ae44864a2d945a23b2041c4cf0105090e2eb8242945328a44d34a2d91b61c7c4754a29934a1c7c4a94a25929225a438f896a944328144d789ab0e26255250fc1631cfa3fd43668a04943b23a4117892e943728044d689ab0e3e255250bca171326265438d8990942f285c4d687271361285e390871d1355285650289af0e2626aa502ca050e2e1ca44d94a1394261c5c39189b4942726bc38689ac940b256c3878956940701b444d4a019402256438d895694031ca439189b093ff1ca44c949fd8d4a124a4fcc335161d27de3a687d31bc1096612c85bc93eb21d430f887c93df18ac15749e98cb6228211bc47f065e08dc55849c78a0a252a496d009129522fe401904e9163154c0b848af858a23d2450c40b07fa163c555484f804200542c7884e912b19447f645998a8a1662443c15f07da41523f1c5fb086e2eb23d5ceaf075241fa3d4c29f19451df61c587e28ecf1b347cb4765866a39ea37cc1cf1e091b9e1968fd08d73247c38f891c85f70cac74a86b482770c74347822f05d609cc3d582fb0e7a04ea35ac6830d7519d61938efc86770c74077868b1ced0be612a833a83c3045c17c417582ea0da40f04673a0061ea231cc20f0709182e20f8055015d15fe6638551197d15ee35682fd0ffa127a299c1690ef9134e03682e68253124c0948f43151111c63b3813e88cb0c74896417d82d205f222ac0f501e2221a229c8a1114a08bc45742e78d1e08bc17343058d5609545aa411b841238b204ac3651d160e141c08ecb1d323afc0e6820f041207dc18183171da61d943668465012a046c5008305156a292c50980ef022a283a182c6ab060a290452889f9146a0b54342871d04a61ae441f8b55138e28ea182ca17022a28542818ab882372afc5278503158d025623287650daa) (ReplayFast.packedGroup 6 0x23c13083910c12181430c912b0b150b86068808f04c20e4401085cf05c2182430c8b950b1708b46b742e181a21abc5bc82e10d7a056a170c2e101850346061840b07fa0e4420180d10c1e179419c85d50b160c1c52e915b070d162e20583fd01a2183c2c585e501861abc0ad82e18672102c2048ecb05c20e022f2c0d10186058c50b818187fa00541c28e93041e0262068c0c307fa00540688385013e080c04d40d18186023c130816308160e5c1c88403072618341c28a4101a20ce47658fd1149a19142de8a2f0bce246c49084c90e2a2452068c0c31482023c130860d02c60e5c20183930bca06042de8f5f06c23f447458317066e18dc06889a113361c3c4ce40d187220e54117868f01a2206c3f0873f10820bac074861f0c461a742494637925e24c438789348c4725e44bb870f12f9187e07986bb1131060604782610c1a030c1cb8391002a007c1c983650d9a3814745838104660cdc7cb810f0c3e0afc4cd892f112e06044bb461f802a007c0878391122e24244428911030308bc51940c38186023c1308391030223d43388619804200547cd4607872e0e4c31b8e028303030c047816308160ff41c88393052a06044aa86071246186430783770afa368230cc3910c1a18644a8460782c63fd450f8a1a8303030c04786070302248a303c60712a20a541c88619845e35ba0c0c0c30c12256414a81631fea2e040c086550699060649b84090722007c46081811e56229c0b48d10845b3ff4115822d125515f64ac8163143625542e0872112a6253c1d684b312990dde4a483770baa286a24bc377143617544b343778ba2173c512430d940625aa061c16307220dec69f808f05920b0c0618163092e284c18688a10bb617142e783770aef15dc4da8719132915de392870d132d0dde2bb81f906ed15de43d870d10f90dde1bb837b064209841c88015003615dc43d89b512d6269c467820b0d52094c44d808900da045457f911c8aef0ddc19082610722005400d870d10fa25b44d489a111a2082c35582530d0e158c44e80890aee01b408a87e115fe1cc224bc08f0592030c1b9826102c6102c20483fd072e0e4400a83950036007c24b860f143626b443b858b0baa1c9473289671322250410281f9041622cc0bd88cb112e02240b4806d1801125e0478163018609841c883930caa196c2be85db092e1c944b582f715c9125e061808f0caa0af424b891f132a156c8944497811e030c32a857d0b9e17140b18377057a0c8401080150036007c30c8915222a26344c58acf0d56094c34385630d821b642bb893d102a0b5c40e8e6d1066431424b897f178612ec463811511211866061808f0caa15f42e785c50bb62de4358816306ee0af41908397072a41e430c8699099a056c73284b30ab612fc3609129121622144888919122e244c16b81170d1211ac35590888c33098400d84030466186405b82b310c518661308391002a006c10582e28afb058c1bd82bd06e60e5c1c986b91c0a2b3c8948a290d821b6428882530afa1864528871f06d214ac43c8943119a2614102811d0a6622d230cc9b110f625144ca820503f2082c45b88cf0f5a226a2bec7250e5626c2160ca5113621cac4ca40c3811e058c1c880c305820b7434f8b7d02b61b341618373140a0c34481860913550c363898623120d0b0604782610466058c1c882c106f634fc17bc0150036399a061c08f04c2030c4278ff48187023c13083910466030c1f682c08187023c13082330722005400d80c3099a0b8e04482c19852099c6b742338042005411940c38d261abc047826102c60e4400a801b080636b452e815b0d9a0b04061808902be1cd2160c72d0e3226bc30482c3120d030e1c8839315ca2582047c1630722100c04780c305c60b04357869305ee12fc25684c31b5a29740ad86cd172615f418688e28afb0e4420185dd0b960a6c6d480070c9e1bc44d742f78afa186417b88df0bba17842e5897712ba25d439683ad12e212cc4b7457d8d261abc01082dd02b63fd4366858f08fe2e5447786090e2e23a223fc46f0f510bde35786190d260e4420182f70bba17842e58b7b02b61b3414d8da90c9e26bc4b389a30e320eb44c884b313050bde00a801f11ae0c3447184cd1102043c07982f6861b1cb438c88e91e8a23ba17bc39119c10b0617180c3011e058c20583fd072e0e4c16082f71e8a38141b786130bca178c6db823b0a220c34192872b0e52264470e852b1196260c08e87f5097a25da186c511133a26ac4d289310e5a158c34789930aee38742958815119a26143af84bd028a25e217bc2c105c6030c047830d02c60e5c1c88393140a0bdc32a865b0c12380c30f88eb133a240c4d289b30bbe158c38c8969132618641d68985096a12a444c89790afa24c423f827915c9187e1928713134226a43408563210e15da17bc40b07fa184c31189aa85830b8c061830d02c6181450a80c3011e0e441ca86b106de1b346db82c10b010b8e061808f061a058c20583fd07220e5446d82e30f5223d417b86b11e8a1b34309858f0b020a4c5b442f792ae28144ad89550e2218142ef85c9129e25444a489530d02158c2bb88150fc2207442082f68c2b0cac77e42f78d021aec17b832b218622241d684b512990b8e18688db0186058c1c88403072618244aa82e3140a256c2f085cb0e2a)) (q (ReplayFast.packedGroup 6 0x58c4cf80f5027e23fa07ac0b7133e13f407a8995027f13244b5839b097e25ea07ac0b7136a17144d3899f09fa0e5c1ca85dd0bb623b44b5839b12f6131c34b889b1cca07744a282530d560d4416b84c711360c8c03684ad130e045c7128142817b1a5c0e840b782c60e5c1c9872501ea02dc05e813f115a15dc47f8e05159e173c4c6866913161774471832104a6176c4b08a01098e224403682e712520746199810705e504fe05e80f5016e13f425f81d1027e132430381ef09660dbc31d8acf20f21c0c36086d90a2213342ee81f503520d4c23888df12ea22344b78319127511c61cd88e51332224c4c0893f06330c841298311822e0eb416b857a83eb23744ae89631116257c49c89650642094c34481170d5a11ac16b83511f0504fe0e881630e4613f44f4813e83a3058c3918373072e0e542eb86950b8213342e78a1312ee23a444b89a30966399419086ab04a6260c4a0846b022e0b5c1a882fd0ffa12741d68496817b03d405b81630e4613f405e81d1097e07d41888a130992173c0f7431182c61c8c27e840b080612cc188907902021b0426483190b82173c32143198c360c644b388dd12ba258c4af89390c6a1a2423582d706d31e7c4b2431986320e6c48b82bd11c90c6648882bd11bd07d626485dd13f6259a0f7c96d13420e6c4be41d182c61c940e840bd81ea02dc0b18725017a074647f89150bba0af447140bd81ea02dc25f81d1017a173c26484fd03de0aec48b41ef83ea0e6c0f741f58576243a0f7c2bb1221074605b81630e46246c25f897703a2266c2eb82bd11d107460b1872309fa0e6c09fc4c912cd02f607a80b709fa008400a801b003e132405e88a90b9e2bc41cd84bf115502f607a80b70992006c20180bd027e07bc2ee81d083df23dc049886a83a312fc27e81d110da0e6c2e7887283a3132422d81d083b3173c25f88fd073623e20e8c0150036326406941a991920e6c461413f840a218c07a80b7040a177415e8860820b25942e488dc816f058c38f88b5016e250c76988a0816f04140b1871f02c606a409f81d11206006c20182b3012602da0e8c16311420dcc50d87ad058628b209fc373027d06a64508373143618ec09fc6b910f2024c13f8902823f047c31a863b1452095435c411f849e058c1cb83930b7a28a412a82530d722924516410582c622841608373020a286a05cc1c51d2202e2082c52f06d207bc32c856081eb058c392871f06e6005400f818301ea03a409f8a1b0582228447381051132042c705832303b2250c16b8351023e23341b88369095214bc792863b130a28a46fe86e0823f04545e484710f7904160c181630e4a04fc16088a111ce0dcc50d80e90e3e047c46681d10ce60d4c08284af126207d44c282d5063244b44a186ad023a1e9436c8e6f1cda1de4567851103520a8c35c413f827e131c26684cf1402258209fc0e90306058c1cb8015072a007c7e9810b097e130c256857711fe2244763897f1cca171419181d911c61ab408b893d131a094c09f82d706a23892370c6b9022e095473541f581d2060c00a801f1262042418c912d0f4a1eec5e488cd023f0dc40fa811e82030dc408040f581ea1b840b182c10e3e276425489310982261444c81d9022e0cea370c1630e3e19ce282897881eb03d45c8862302c61c8c48385c50bba173c3708505124e25d446f8973063244b42b1822f0ce5280627e816311fe25c42e789ff8736262a4fdc4fd0bae17744f4c99b073625da07ac0f51722058c38f837309fa0b044ec897901e2293c80686a3133a0e6c2658a2493b30e441ca89fc81eb058c39289d90c461154266892901ea25c24ecc71f06e60b0449880ef01ea293c260897888ab115449380ef111924662bb895b12b21c2c4a749138496256c38a89548c3f005400f84cd0c3d242e281894e920f14144bb45018a02265247fc8ff135a1cb44ca48ff8e461c944c848d591aa3cd247dc4c1111123c6282886c91cf102400f817f062205ea450c8a10e3e1c4c4da48bd8d621b345bc815a849722f43968717132d090e01080150486092a46cc8d913fe264246cc72d0e5626aa46ac8d5132e1c4c4c948d58e561c644d948bd935e1c644c8483393161cac4ce4813875a12cc4c047ad86de18ec78d40b98036100c05b80b90c7641e23d4c5d711da173c16489ac811f023c375473f872e0e442cf85d71f091cd616188ee8e63133400f8015097e1c160858b908d1f0ff400a80988d0f0c7c0798a0e8ce31c444d546378a0225ea311c69714b1187e25f810a8c3323ec39389028bcb102c20185d586c23b7a2c5c3e7171913f604783911b4d073e4a188cd113205a40e78d0c862314bc7374111802a007c08484c102210b8e1b08f27161d0b8617082e3132e1c1c4ca42e38e221c744da42e1936226cc385899282fb006c201820f1711034628188b48187231c456893d02fa2242047c58b05c2034432a80c302c60e441c2808f065a0e047e88365149a28bc525408f8186162c0688b7909fa023c2058409072a0c441b2835f0dba1602047c0d109fa174404782610466030c1c8801500360e0419b82e289fb023c130823301a219541cb8393018629042de83850b160b8432d81630bd20efc2ea84fd149917561c88393056628bc48b8909123e2474117871d1afa35fc6c28c8700aa1c122c5c0d10186) (ReplayFast.packedGroup 6 0x40473280b90a5e045205cc0b703c2256c06180bd12ae19fc0b1871d129e03444738a1b023e02e4460411f872a0e5c0f080b712b6040473280bd12ae19fc0b1871d129e03440ca811482073a444344101816e02f44ab867f02c61c744a780d1114e1a944e340d1816e255c0b181e112b6040c4a580d1144a12c44a6811f0cd21a8c080895111820474265888906561ad43fa883f0a2220740e886fc823f255c51284b1129a1a9c50d82dd0d620e5c1ca815b1cca1b0449b82d706ee177c2e38951145a28a42b18329101209ba068c0b7020603444a5410387220e5408389fc81a302dc4ab816314360b740f0895b0d6213f41cb83950736254435185d302b639945168937166a21143c880d102062222068c1631436174c51681dd016e255c19486a7072201b43e0826d118208941a68655044502f605b84fd02c6034405e89550e42253c25f84b3099a13244a5894d111225241cd846b022e25442eb85c10afa236c4a9849d04a61fec411864f0b5902f627e85cf0bb602f4122895081a302dc0b18731129e1c844aa85db129202dc45384fd0b9e25441cd894b097e242a061c0b701a2047c4a780c30a06229a061c0b701a2030c0b1811f129e1c844aa85cf12a213f409d80bd03f50916173894a827702dc06180d102c6047c4a7872112aa07fc0e6813a83ff173c4a884fd098e252c1cd84cf129104ee49181630e4225542e7895109fa222409d81fb92960e6c2ed89488277173c4a88391072a1a5c26184930bba252407488db00da04ea08fc0b701a2047c06880b7018612fc4a58505114d034606180d1040e12fc10788f110b903460f08409072a100c1c980d1061e0d941b1899711a214f425382451311034606183390701030e0b180d10e3a078405b80c312b6253c0fd855b1cdd07ee0b180d10e3a02dc061894f03f607e443441fb816e030c0b180d10e3a253c08a811f840a21a208ac0b7118224dc36281630e3a253c45383450f7a14144a588fb06ae0b5c0f080b712b6058c50d811f20ed030e0b180d10e3a07340f084090042005400d801f03e6060c08a82e1142e44541b281f70236231c0bd8891061a24f416b86c506ae2f2406187bd0a2241dc1528f250c76263412a8914822b058c38e81f303060734204801f03f6083c106817b10be21f442d8115061a219a08ac11506ca058c38d887705ae1b141ab83450a661ef42889077054a3c9431d887504aa218a0f9c1f3040e083c42e41f38042005400d801f115a080c88a40d183c202dc4ab89b306ca3a2c05b895712620d7c0f980d11132119407788b5040621e2068c993016e255c0ff80d0861b0d943d741f3816e255c0f089b306ca102400f87a50f760c3444c81f303fe23340bd88b517921ebc4a1430d83c226cc1c9830d022a045c466853513090c3605b89571262073443c8203067622d20f0c0b702c61bbc0f082e1061a1c1c4ab838506bf083c43c435386c640c218cc20f070d0c360f080b712b2058c377818105c1078637781630632078418684bf06be0d4c1c1893309fa12cc26484cd130e25ac44d839b063a267c2eb85c111da0dbc4d34353897e0b741a9438382c61c240f0830d097e0d7c27e892f09661324266898312ce225c4f4831d0bae170447489a306df01b41d689c286bf25ec3848976861b0c34384870b13210c364d68715132907862ed85cf03c2267c37784fd0812005400d8403072625ac1cd897b06be17142ee84c7095a26544d388ed01120c344c385370a2e0eb462141e18b9e2de418c86ef02c61c2c0f0898b097e0d4c26685cf125613244b184bf12e6005400d801f0726224c08780f30b8a17744cc808911ca01b44098bf283c3176c0b1870b0dde1aa420480150036100c1c981e106660d7c4b884c7095a22442ee897f0a6e17144718089022e26340368327075a094c8628b031886209c37987b886bf2de418c86ef097e0d4c26684bf124e0d7c117836e86bf12fc259896f0b9e0d7c1b7c5dd11bd0d7e4468021002a006c1c9826100da09240448c21075a17144ba433392c212fc4ae41e182c61c2c5bc831906721bbc27e847b073625842e2896506a624940f084b312bd07860b1870b09fa0e6c4b0833303c22b7c44543538d5e102c2048015003e133434c815b0dba0d7c1c187048667209c3df8fd1121d07863b581e1064307341c243198dde02dc27e816312b2246438484bf12aa252c179c5cf09922544173c39b129102de27e816306e602dc377870d1232228450984c9097e173c09fc96b01eb25ec1cd899e816f02dc4da816301ea0dcc4d88325027e267c34082e70b4a0742173c0b7136a058c07a82c106e626c4192813f133e0b9c51284b1130e1a04353907906d6233c4a2835305ae04743a08163143607742ef8a2c85cf26c427e8163073625ec77e883f109220743af81d120f2233c1b5894505ce12a44c342e78d4e047486381f582c60e5c1c9824f0b7a28a412a83ad0d72127c288912883a3286c30d863b0c6a1ae45148255047904fe0fa816306e603d405b89b5143616fc51482c113620c9409f81d1145a0774512836f0c762b3c38190790db2144429588cf128a261c1a982d7075a04742bd41f582c60dcc07a81d1145a0af435c41dd9436094c1288a290c0e1ae20e8c1630ba6286a09fc0f502c60dcc2e88a1a81eb02dc3d480b709fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e44b586af16f20e5c1ca86930cf61b4c49c82d70d82173c4b1865d0c3617141b44105820a17744b441058106116c05c896b06aa258c08f8681017225ac0b18261020a2de419287130d7625b441f88411e8a28e440e8e71121e1a7c12a8925047a37fc30d88f70c1219721aac08316f21a6c0b18a3903a725b4389811f8c722522080c1d312f1020e041835506c20404436808316f2047c34e8a3907722dc40b14361897e0e0a0e9c96907362672080c47b09fa074c1aa8465099a0d84080446583a60d5423284b309f60d8423d83b909fa058c43981ef07361c4c4b444fb86aa047c1ca83930d9a3aaa1b0c3b902c62d9c041811f0d360d82232c1d308f6020c1aa838309ad0bd6445839b1125074e1dc83550992132c0e98323064a22620e9c11f03a60bd434d887285eb0ee4041816305ea1c4c2e8899c85eb020c5bc811f147217444d0423f8d361a7c49541d38d1a0ee4041811f03a608fc07988991d121aec44188411ce237fa11fc1d301d215c4041811f0042005411f89310d3e3a2461782f5065e091a11fc16307721c4c08f887d10ca1b3473e41d381062de408f81d310f208fc2328a38847f058c1dc871310f9074e43c868d0d761cec420408382c60d54041811f002a007c281886910ee219427d87291c3a21e442f84bf0d2613344368a3910b6043c18380f303a636dc2ad8b2680ef08fc03b4503823e0b7434f8a3909f513fe1d68c4089f7058c041886910ee1c5c43e44d385ba1a7c33d44a78d9a3df2250c72d02c50d5e395816286ab0d5c0b1435186aa0d444a34377820e29621abc08306ee21a41ab8870892f23644a789570e4e25521bbc11f0d260ddc43842fd85fa092c4a744658d3e21921dcc08310d10dde0418869023e1cb438c887706c322f443e43578e5621e219bc65b0dd50ca64a6851712b509b61bb88ee8107020c347424585fe0c1c1c3422d845a1c543878992845b19c44c8420d8d2628e2041c0830709081e38a816283eb1a7451c41ed8786312a041c1ed040e047c0c180830812100c43681f310be3e5c366887d0a7a146c00341e99d1e3a4c30f41c98ebe2062047c70f0e4e265a041c08f023e0e5c0108015072a006c00f816301061ac4366836503ea072488a81e910ee05f4393867b0d2621e20f4c61b023e1b343588397072a2de431a867b10ea1a6c349869f10e621e443288351c023aca0e4c11f0106387442f8ff110de04741b28db70a221b34358808f072e0e540be867b0d26188443c417d85fe0e02041c4fd02c6023c130847b0816100c1c9887d02fa21c40e488770e1e21e42668083099212cc42d810110d621bc03685c10c7e21d44fa86c6839311ec0be887109fa023c08f839707220e0c43c832903921a6c302859f0ba216fc112886b10ea08b4129883f108a20743c8826d078601b42d6885b0c520cdc1068b0f10c5072623d817d10e213f443981010392218c0f487bf0b8e21d20f4c47b070621e440e883f048a2b7c42d41c988f60e0c43c808f0d0609841b086e71cd221941ab885b03d207243ee438389fa173c264810082fb13f40b187110e2a21e443b85cf0bb60402047c47b023e218404781f510fa05f443b816309fa1c3c43c85e10bae04020bec5d309fa177c080408f90c2023c2e485dd146a058c43c8e9910fa298c38887a702fa21c2047c86108f6047c2058403070618fc2e185cd0202023a1c1c5e5066a047c205801b080636dc27e83870b6e1e9c32185c30b9a04021bbc3770a3622ea1bbc5110a2e049c470436b89f61eda1afce8d03c10d5e4308865045e21ca1a6c397072a0b748194259872e0e4c12c4127872a0e4c09384a686770cac1918956816f02dc05c895883c302e40f089b48107005400d8083010d0c3e28c8988861b10346a142fd8a86244a179c6950e7d0b9e015909485c30c7475842a58d622cc213fc41b22e109be1959130848b0cac35a423583da3da2116c6831669088e21b87a083ff00ec82541fb887a0ee20fac365056902e636f80b883bb1f4457941d1804e08d2075c78d01d501ee0c5807a82770614250411f817221ea08ac943120609fc48e40c3934226cc4778337065a227449a861500da08bc42285e90f22181c4de8920817302e40618384820708b447288d70462234a080c87310d60e6c43640bd93fe25c205cc0b702c602e449180bd0202253c39089550b9e17140ff895112a6222418e81030bba236c12984d2820702dc05e8101129e252426184ff1295040605e80b70172248c64b80b7020212cc4a684bf129613f41cd89510bae15f446d84cd0636222403689c2820312fc4a582f309f902f60b180b70186286c4ab871d129e02f408140d18342343205ec0b702c6255c38e894f0172248c34581e112b61444295852f129a230408e80bd1112034451281151032040208ac0b712ae0c7c3fb8e711d62040625e894a81a302dc4ab82d5063e034449b81010ffa211c7594101816e255c08e86a702c6286c0f0895b093e0eb44a987c10c6a07d2068c11d016e255c3538163143607844ad8397072a1b64732836b159e186c31a86b914520d6c12a87b105fa208c3fe823d10322544350894a817b02dc0f0895b02c6255c38e894f0a56253429788c1023a144405c8923063e13043fa894a8173078405b895b02c60e5c1ca80bd12ae19fc38e894f01a2) (ReplayFast.packedGroup 6 0xff400a8163144204041028e89013d040603b80c302c628845bc81010722074c34e8395092604140be84c109520ccc1cb813d0bd21acc303867b0da603a4041801501a601343048ed9020e0454081868107121aec79688411ce20bac46b82c3124504f651080e90b9205041e3807481870604041833b020a0ccc08081d30d3a01dc1cb8391004200541ca8527092603a40b1808f16f219ec36980c3113204f42f488eb0c0e01b4193891d04a209cc4988e89048e44aa09ec08307fa005419a85c9045a298c32e86091d7e027a061c163011e03a406187111122185441f881d027a0cd42e4822d131a1efc48a413d8c2a211c39e88e300da0c8409e40c382c6023c074889d128e0cac30a82d7107e211c39e830511de030c036813d03aa07347504305913a0cd42e489a9045a248418288d106c63c0a116c083002a007c58786e704060422047c22d1366023c4d7417d80ee05f4192833d91aa058a192c083064a0cee1048384864b04040e9869d072a0e4424981d3002a006c04482792256020c00f8ebf021105f603583330202074c34e810500ee020c2048391072a006c20184930952130407488391cc605f42e481630282083c18c83530ac105061a68325136622644c289a50676045c1d6856302821d8c40e875f0b4e1bc424f43258d020c9438986bb13120cf444e434d92ae2534444811706563a5430a417d8036074c08083910d3a0e54249883900ee020c205840302fa19141a68a2102c50d361078b0e866701dc4ce833302c50cf642381170e7a0502199c9a10e261c444a8818113150c3e1998997061e2342199c333118e145c46243338a36147c4bf431f9342260428f88c883ab265c44e81d511a10b0626f8820857f36541e08d8c84b30e6c4b741d380ee0782080c10500ee07bc080808303a624b40b187110c7202f20e9c71302c505f62f682590bc501de160807703a605f404180b7057e0d9418c42f58ed22ef2160c1d302fa081a0eac32b03a90afe05b83350bd90aee15d83c30782313215dcc45078e377a118c083063202da0bec6cd1f2e058c0be807703a604144f48729020105f635886cd047e01dc082817d046224ac1cd8767124d08fe1cb839509a505f603b810112ae07d41b2817c84631b3403b81d3020a08c40fa89e9125a0d940b18727017a397c73484d684630c7c342866f060e0bfc0e9810502c60e0415d407783a608c40f482ff060e01dc11f838112a908fe11881e903a61b3418383fd080608fc51d845c847f0dcc0f483070d9a058c380849706f6156c064407780ee08fc3948162847f08fc08281d300ee08c40f486b10d9a0d3434d89230d0a0c7c0b182bb860e1b341c88395092e1c0470e852b0a2223044a6811d0d761fd441f884712961d7c39e849f092613041e180e90282222211fc23103d20c1c17f81d301060c6411f816280ef08c40f4830705fe074c04189ab02c601dc4ab8319047d01de34d839707220b2416388eb00ee240a11fc65307fa100c22e80bb0c1a163c30c829316d908c61188181016d01fe03f90f08463074c103ca1702c5074e5bc81d306ca02e410381e9136208c4745893284632de40f48083012a02e44828e991d0223b2103c1d30172020c1b2811b012a04141038905113626c44cf8615073621044bd8e71047e24cc11887b51d7e22da11fc083012a0ff400a8e83013d081e04181d306ca046c04a8b79020a28e40fa867d0d3e0404103839b05ea08fc106ceb3065603cc7564207924e25cc47c82311cfd074e5bc81050106074c22d80b71e8a28e40fa81e91c3a19f40d48101125a0c94103897312220aec47c86090cba186c31a897504aa3392103c105064a1a7c33e8083073608fc35d8e7f172e210411282f51ce2082c17480e91d120c4c08141d396f2074c0f480b683a7081c0828b7912a20e6c0e9894a840f2de40828163058228e40fa869b10660e6c4b8872b12f107a634d8a3883a707d405b411f96f20832082c1d316f2047c08281e9040e083610680b6840f041408f894912c20d5c4b441e9929225844b6871902c5074e08f8949020a25842508966823f04144b08083057e074c1b2811b03d2259c0be811e83d32de451c869d0d26136a0e9c2bf020a2584010896d03a6058c38889690bba0ce42e785c503d23a245ca41e992c623740108015124a0924117896512da3f444878a630c5235e20e9c96d020a25841038966823f28e40b186930e4e25a2082c10512ce074c4b4811f12da1c3c0b1411f820a259c08f81d312d2020c0b187291292083c3b241d3820a150c0f4896d017212fc199896b099a074a0f4c11f0b962594355833d020a259c04180b912d6133444581630bae12cc38b896312be252408b820f13f207a41c3890f124a0d3c12a87bf05aa0f4a08fc11f057f02e44b5411f823e25a446e810512ce150c04184cd02c612fc19981d312da1c5c4a4820f06722c3c15f890e83a7058c445869312ce0ff400a8a3905ba0c1c3bb89251b6e194c079858b1679047e08286b70bda04144b3808302c602e4394870f12d625244b6869b041e0d9451c82ff070d0416082811f12d2020c22d8163017225ac1aa83610c1219742f4863503a50d8646e88f70572243c30385e8823f2374041845b0a86173c259833312c6257c346846b0302252405c896b023e182416188f6823f)) (q (ReplayFast.packedGroup 6 0x1a4c0ad408987fa005404f40818dd6006c041840b07fa02242e680810bb2177c2f08613018a02b407784cb019103be35881630d9a056c33e840b080608fc19080ef06020c5c19a86ff1b6e125c321852f11ce156c75e807501e2073c35d88470e7a194c4bb8897125e1be446540f1916622d439488a681df0a54205840304fa18ac12b40c5803602242ef840b07fa17643098083010207d4056c2ff06120a5413e4089803602b41f6801b098a07d403e86b10d9a08fc119808901062c2406284c304ce040c46b888111d6024c18e865f08a502b600d8409080602b426784b90996032432a8e970c1614e2064c08302c6125c1b2811a818b07a4306807d1612099c52340ad8d621b3411f8015003e043c05680c503d2183403e8b3d052623e447980f31105031605686b10d9a08fc081860900ea058c3298a1d133502b600f86b10d9a08fc00a810f0466006c1df86df02c601d40568cd2817b0fb400d40ad89060fbc2a88bce811301f45b6401b81e201dc34986af0192041404183930036056c3698089015a156c26684bf03f212cc0f680bd0b9e06a40f7831f0a3e096205ec01f0726041407a801500ee12fc08580c90ab607b4041820f03f210240bf8c490816100c0ea822d0b82175c31f80bd135e225c47489770de2031205ec3930bae170425984bf18922e4405e40c580da2dba05ec455017a2274477898912b626a44be893506460dba05ec6f10e2e33144608169126d02b6204801f00ee1a4c357801b02b61b4c1c98105011203d40bf8c490192020c2058391002a100c05681ed018a0bf4125820903ee0c3c256810b1d1e03bc22a8547127a02f44cb88c70b821bc40b48be90c7e3452077c083113e07cc28d88b8818b04141c981ed189203d40648077010617742e785c5018a07dc18784ad035207bc28d80bc818b031410a84bb061d03160e6808303e2049c062889112fe24f44c688e3132e01b419386ad022e050c16b835904a63892062c3930a9609b41948719113a26244d4806d09fd02b603b8105010610242018b930a7a12b40fb82fd0b9e0452044c0830196032200dc0c900ee0414041839305ea03d4062816502be2de4184830705ba102c00a801b080602242e5863f056e02b444288a3121201f40778b3c81e301dc078869301920414041840b08060e4c51c830706122de417a82b5018a0bdc2e58e5281eb01dc078869301920414041801500360e4c10181fd040a058c07a85d70b9e022417e82f5147103d60b180c9010608140f581fd040601dc0788693020a102400a801b08060e4c07a808905ea28e429e81ed061e12b408ac0bd027a24b207ac16300ee1a4c08284090806177417e8a39060e36dc29c84ad048503c605b8409003e0324041820303ee05ec107820900ee1abc082839707220e5400d8403072602e40f088b7132a233c1b280f505ba1a64732894502d203c42568129130e14e428c81ec81e302e444d88b7002a007c085897b01e215fa07ac995116e01dc00a801f0212188c31b40c980ee074c1c2817d00ee1a4c20583fd019203d4366811f0dc903d6064807701ea058c00a801b02821774044807702c603240a085dd0b8a04520a0c25100ed0456064817d020a01dc34980f50d5e0e5c1ca85e716f219ec3698115125a09cc1a881d90966158428884710586237a08ac0770d26032408a817d072604140b180830812100c25f8377095a14dc08181ed061e0ab40108015048e0e4c04183fd1f420afc06986f101663cb439a895a819304540be80f502c601dc08285d70b9e170406482fd097e0502064c693002a28e476680c882831afc0b182fd09661024201816305fa15842a081750a221a4c3578015003e1ba437586770282043c0c981b7037a0c541278245111225344a5892311b623d408b80f30d2208ac0368f4c848b0d44122871711d225044c189a3112e0c9c1884245935224d444e898911de0b5418d8117075a15ea0bec077070a09140be860d0dd509160b184bf1f2e1b3474482fc82fb0e1403b869302c604144968b5114723a240ea40f582c601dc08284c701ea05f426681d30c1a18241c28243817a24b439689e882fb0e140be41ed83da0f041e38c4283db07b46ee417d80ee131c0b18115016e1a4c2668dc30486032451c82730b9e0bf2064c02501922db41bd829311e903d608a817d064203d4192830481eb01dc26380b90d5e04141cb8395048a437c33d82f30d2603d2192c077016e1a4c05d8a388643024c041417d80ee19dc3348305147205f2182c077099a131c0b182730b9e0bae1c282fc84e7058c08281ef017a1c641c2892c84a30bf425f81d5820a24b44f4871703dd04560ea86eb00ee075408a8105004200541c98b7304a2177430286090492040c03a83c11ae109460b1807703aa1a4c08a8105002a007c1c98a39070a0bf426684bf021208b403a84550782338a116c8b3114e1c5c45c41d580ee074e0f0817d9d8a02da08ac077022a020c15681419fea11fc427413d8e3207ba08ac01507fa027c03b801b022a11bc044411580ee05645c840c3859222ba03bc0770186058c04781150105030e061807703c218143754101917222d438988a68187030c03b808307fa100c080845d02c6045608a820f144104560b18107870a2882080c33703c1030e03b80c3067a074c06180770106) (ReplayFast.packedGroup 6 0x1fa43e48747073e0e74039822701d90456014804f083e0f141c687e70fca1fa43a687d30e8e38847888773204201cc12a835b023a09a43ac87b90ef6209c2d485670f6e413427281a68223009c006410f86ca36da046c295215101c66bd8df1171501860308d4100e20234014841f078a009404482670e8e435c3f4810f08962d742a2810589c2358a046cd4100c201c48b58d3880e3041408881390c36013c20f83c521ae0234239826b0fce1f943f487c90fa61d1c8108071022e354c3ff8d7a820b0414088c02b1aa50416082810f8ca235a2082c3c5083e02343f287d32042013c3f4874700e2045c3f387c921ae09ac2398d531af62e2c8a2847d0ec620743af88350fe2126a05cc2651751018614180b91a8204140148225083e0f14035808904ce1d143a1874721ae1f243e987e90ca61dcc810844b0b4212540308571073e355a030c6550bf6106c3078d570a86186c1cf839d08f6075c64186550bf6111414d8643094e0aac03090f109a904168538d330056040c3298d3c81730a0c6a080b922ca194408241078f92325414741059a824594080c6531ad902e66a0806b088e02e40698e571a6634ec07ac02b020502e605c802b1a7d02e66a080b9052a34cc69d8102817335041e280f5017234cc6aa803d0b1e2e9a05ccd410836013c20f83c5004a111c08081030c96184c6168fb10c2217fc36f8d3b1fba060c082826104ee09c403987450e861d1c40187c90fa61fa41cf90210a1e1f6c24a854301723b3c7739004820b39f400940f59a7e106c027841f078a040407a81030c96184c2f782c50ca201cc6b2915f0e85040e20f83c51fca435c6bd8b8b08e61f943f4868d0906158c3e987470af24084173881b022e0c9c78b41018ae2163c69d8d7a81eb14440b0841f0836013c1e280f521ae01cc32587450e96184c3e485ef073a13e43be40f5858a03ce20f83c51fca35ec5c584730fca1fa4346856304a61f4c3a38579168610a41738815022e0722078c2a916c61f0a077c66d09ed03261508267018f0a4c0bc40c58c9e109c1c680c38bea0a8442b8f4e817b0b6416d872e817335946af88951ab102de27a809c816710e457d40ad8752187204acce71d3a072a047c0151e62031c3804089878a0f6200ac01509f9006e2e1863e802b005400d80b68107107c7c0814f076102061f68bee80ef108c010c4251935007e3f887e4803702e400a801b1362005419c835e80370054010899500361adc03b801f0bbe1314476889b0ba2267c33a8845108e205c39e85c7134e158c0408e8313b222dc25580e903b609bc4c34081802a23b44cf8681126608bc2bc401f8d6e007c010c01b097e12f403b401b810618e400d401f802a081a00dc01b002a007c103401b802a006c05c897b06720d940418ec50462080c010401f8036005404180950172007c2e785db027d007e05c80150106102c1fe80770bbe171c2e8861708b218ec00f40218a0222da00fc8ed123e0ae4482401b83c2005637580150036157c1c280150036020c22b8077003e1a4c51c84bf02c6116c0ea85d70c1a00844aa88e905862402010c0c311de1c5c46d401f802a020c00d845700ee12fc0b1845b0816100c17f830706123cf418c8db703aa175c2e0860d0c7e0ac479680bd11d20b1c46d401b802a100c44740158036020400f80150042058a00ac0151d7e020a00ac089002a007c04082eb02c5022600d85db002a007c0408163070a235200ac01f0102006c1fe8015013e022425b86eb0c12023c0b140898036020c00f808101120c3c0fb80ad0bb60cf2044c0c50112020c065801f08120204201853718a2007c2048081080614dc1c98de3039a02ca062c01f08120204201853707fa005404f8609015a0c3c00340b395aa0582044c01f0812020420185370106030406583fd002a027c00d83bf0112182414a80ad061e312c655901f1b2102b604181f705fa058a044c01f0812020420185370726006c04180cb01820efc6f7830f032a32b46ef8bcd17a23134215851300561d3c3a88757170e1f243a387d703ba099c132839d073e080476d402185fa176c46a401f8042006c2648089097a132c0408083002a007c0b180ad185e042c1028e89020d02b60b1802100361324044823b0102020c205840306060c041968a210ba218242e3804d1dca1162044c0890102058c00d8083040a13240108409080612c42b08541046a28841f685df01a602cc79680ad017a23bc38988da817b0b0c15c890c815b255c16188ea8043006c26580810106102400a8403003e008410280bd097a12c408785610a82020c0c981bb01a5008600d84cb0102060401084bd1156229443f869105c239c442084c9116a04042b440218036007c00a8109097a115401086d30d82060404080830992058c06480c5015a07e4077837b199103be4ab892311121a0c10640c5818a255c491893711121a0c1a2912f05c1031650880c50e2624d45cb889c818b24c44a1869105d244bc1a240ad919a230438988d08043006c00a801f0042132c08484bd015a115403e8b3c815b007c00a81091156229443f807d01e62cf2010c1810102006c1df8021002a02b40b18101144202f426584bd0222177c2e8845504920314304804d19b62fe480f8c62819325f44bc87131295031601080150492040c66940ad8d5e))) (q (q (ReplayFast.packedGroup 6 0x484001841b001502ae3298cf48017107c6488ce100aa40f46888105000e199c1f94003804a0fb432a85fb0242405c6b781590066106c2fd8c910006060c4f58b13020a05a41488007067e087414f80aa8007015420d85fb0006344408281ff000e11ec80e400380aa154c20f838d09ca05c479489c1032e035400580030e9e1d4c401878b0ff21e143ba829103c611ec16487488157067c055417b850635bc0bd8c28836f139409687750a1617cc344846b090d05ee5eb821b011105260a2817b029106a65df844e82f7021c0bd841f21ea154c80b89c902ff194c6ed417b8fce1f943ca901702f60dd46d4417b87da405c1c6802516d636142308c87208240046c04149828a021c141855302922f5c4e48c3c82930a0c6b787e90e8e1f9c3ca808906ea30f20a2c087029205ec1f686550bf6186c1e08025083605fc0188121207e154c78987e70fca200c3e4874d0fa60e7c1ce857108f62ac40a286df0352049c62f41a99506142c26e84e5020211040b98c6e82431114832812082ff3c4c3f2903f07da19542fd83c1004a05fc00081a9165e048462e84631f8e110466c41a99e261f941e080010caa17ec8518c8508c62f047e3417f9e261f9c3e4903f07da186c1e0839f073a06a40bf8b2f024231720bfd0a31909048601980bf024105ee0a4808702f605fc81f8f130fd21d1c71a8bee82ff40fc5f681438056050a0bdc17b010e195420d85fb0c360f040bf85531e261f9c3f488030f921d1c1cf839d1c6a15c40d4847b15621b7c09381810a161374272813f17b506060c38bfe824f07fc0938f2082ff30740a1c3c11e261f9c3e4839d073e1a343f487470fca1f4c0be81428293021c0a4817f006200bc2a983ed078206dc5978cdd00c2060462e41b7a1463c4c3f2874d036e018464241b7909632320bfc149010e05fc78987e70f2a0f043e4839f073a0dd42a9903f078206dc5a281a907da060463241b78352428c64d41a99e261f943e9874d0782051602a846317aa388476d814520f906060128447017e41044f1417f87823c4c3f387c9073e0e7423d848108fa35e478987e50fce40fc20f802500c20fb41c6817f18ba2cb45948b2f207217c4221915f19b105fe0ac81ff21462c6c58e8c690be204b20a4c14902f700ac0188c1c82930f040438f130fce1f943f487c90fa61d1c1cf839d090205240bf817b0ca230ca0bfc17d0ca2309a0bec3c1009e1dcc03982530ca22d0a0a4c087029205ec78987e70f2a0dd4619417b810e3c4c7ff87e882933c4c3f387e5183a050e1e087c9073a11f4240839f083e0e3402790d708e6099407986ab00e2137c05e85f10f6d005600a8148827f005433c4139802a1e22094c0151dc1046e00a8fc4820b005471d4101802a103a07fc01501fd008e00a802281b7015407840c78ca22c52043c0db020a031c72880870235036e09480c782723504080811b018e050c06d41018202031a094d0170235031e063811b202e04a2063c04518fe031c0228c7b18f20f0408d81050caa0fb409f89e480c310940304165878206ca0a7c02d001904e66ad8139029e04a20a2c145054639e411e4105820a00220a7c14f0782354a094c04518fd04160828045088e034c09490170287005420d8789028605946a041798066063c071815910723f220bac4830a1105960b283c11a7d05a6019818f01c605647fc8ce71f91059600a841b0f1210948868f710895056e42583a90fb5050e0228c7b18f231f41e087db0fce1f241f78c5b031e3f7463a8031073a11ec0ac81fe827b1f9c3f287950e9a3b22080c10107823554757874d0fca052c6ab4101a04e212c3a687e520fe04042264105808a111c069813d0286405c0228d5b1a1a31fc20c8025020a201c42c8cce820b2d74082414f883e41ac4254143801204f40228d4118ee036e68690a7028634fc425874d0fca0e3420f84e50e9e1edc2fb85f90ea21f5c3e48795053e01541e081411fca3b6c83e86530d56189c10e8031050e00341ce82d701b60de20a1c2931a6105060d08598827f194c641413d82520022063c045018d04a6022844701a6405c063d0271a8231dc6a48d3f00c33abc1d48894808b011408d8061018e39440948123010d04a606380611ed6064c063841910b2046a063c0450236018422380c70252048e00a8f89083619e40bb9084818f011408d8061088e031c22380250246106c094c04d1aa5048e00a900b088a406c0198f891e3220a48428297032617ec32a906502ae09ec80281c70245049e19882f080c3018405f8c0c810f0d0c14b4045823601140438343023f2784728411b80c23032043c045204e01840438c111aba356c6a68e57071634d441084e509be343442a8d58810f111c08d8087018f395c0df8d52810f015c019811f077e0f040438d551a6609841508651018d047e6a485f5071a194483f829d0fce1e54147837509ca34dc42a8d0c8237306460b8c0f1cae22545df8c0a808b02fc0228061182d011603080bf18323044813841b008a302c1ba87370fda2254607803f0b1a36d41d34045871a194405f8af9004a17d408d8c0f008a3e641df829d20fe30543f38443051e1374361411b8bea0e341e088950fce0a3c3e484e5209a0fbc6868c1522d22faa08ac029009e0e343f280bd0fca04543e986ab0ee503b601487e70fca) (ReplayFast.packedGroup 6 0xfd40458ca1008e098414f80ab21f5005e1d58003016a17ac20d840107f6032c429807d0122064401d80171772010406a8ca08083040c0a440178756000c05a85eb083610041fd80cb02a201f404881910076107c223804d03aa2c8c0a28cb103a6112c3f287d30106192c8848017008e016402d810b075e11ec24a881101b6010464541d3964601f42a1821904260d8c0e94083888e0134591807d010505162f5841b088e0134591840107f6032c0a8885300d601f401d80e9083e15143ed87e50fa6281c44383ed010609e42ee8047136e192c0a289e7075e045c17d88108107032c44383ed008e021404185a1186907560a8807d02061f947f28f810c96150c832811304320d940e9c3ed010902d605a83c1078a07541e083bf0756111c3e28ae4816b02d40e9884d0fca2b547c041d780561f9c3f281150f921d343e980f5216a0e7c7108edb09020be20e9c0b50122074c853865503ae30a40ecd10d0fb641ec2a881d9203e36020ecc5fb08823f1c6c387430111075e39c81d383a602d20eacfd71875074e7eb817e836f407c6c1417f90961d340a4c7e50f0241ea05ac3ab000602d41e083c502920a2c24c8c3a82933f5c07940b58122186c1d580030322111c0bf80b5206a01340db40b582fe02441d58003018202d47c08551196e2f9c0aa803b03223b6485380c10292429c0dfce35191d02d61d58003018205fc048861b032200ec0db90a70caa3b640aa8bdf0fce1f2485a80b508f60f7a0dbcbe302f601c20bfc3ab000605fc14584991b4d05fe20f817f1fae11340cec653194905fe04887e90e8e3f5c5f08ca10112429c643417197c602246454109807a1ba2081c1510e9a1f4c7e38f111c423b6c88481950532168400b805900b60844324863d0211036e1ff83fb0df606d42a040d59f9e09ec0ce403d888200f2048c3ab0006111c08180d510a617ac065841b02e2375c1e080a105660a7c04840d58206036c06a8c5482070eac00181911fae05fc2f5815101962c8420d8291036e0efc1e08fb90116040c65041b78756000c0bf85eb1fae06dc06582b3054202420dbc41b002206da0bfcfd701b6111c06a8c3b009a01845f1410384c22dda06dc103078a0eac0018fd701b605fc00880c11cba06de223804d0ca2348c6ea84e50b2105fe1d58003039a05f61e2865120fe1f943f4874d0e8e3abc04480f51941036e0818fd71bae01c43298dfa81ab00ec1d580030322126420d8fdd1db20a44081824d01aa036c0be8c1e81b7036c2248be082fb01845ee40d5871a30f45f28c27043a212c1e0803100aa05543a787510e661f2406a8f6282070a0c01d83ab0006064476c90351fba12640e6815502fa0f14148865102060324643813d20fd040e01581490112040a0bec3ab0006055401d81911db240d47ee8499028601c432981490112367a0a4c3c5083e1d143a187470f921f4c3f490b520423e0423d84950a86160a0a1c04f1b0a328c70d808880e300ac23990d704ce01c2079c3c1078a2f82012c65102fd005615c8aa68007000c01280148157194c6ec403d89de180c0804025a14e002200ac015000645ac004803d010e111c14a80250b1e09e410f8247044216f405580f308c23242079c553083e0e3481f8f130fce1f940e9874d1d5e3f7462f818f18d502ae14a858f00263f742a9841f071a02ac6518a2f1c421d3c3a681d30fca3494120818f077e2e442f440ab9fba154c20f838d207e3c4c3f387e503a61d344258c65031e31ca012c0d31cad0056001801522d6021c01280f3088e0094055804d213e30ea055c5531cae3f742c780ab017e40fc78987e70fca200c0ea817d031e1fc45fb40f3810e111c5eb87e501e60e3402690011ba103ce1e2841f010e2f5c02787e90e8e43343f388030aa608941c682951fba163c0c181d301e605cc36f90a904fe192c2f7829c81e703cc690818f19dd009622380250292154c20f838d1cae3f742c780ab017e40fc7898bfb0fce063c0e98c08804b111c012814880e300ac1e2841f21ae094c0384025809e2f5c3f48747219a08942c78025028633ca012cbd70fce154c112841f071a3f740e9818f0286349200ac003037e021c2a98015088645ac01280ab177240bc61d40ab9cae02fc6144015883e0e3404383c5009e005420d841908962ecc5db8dd70fce1f943f4865110061f4c3a38473204243342d18cf122d2348c0c381b6802b45ac0438009009e0f14221841f071a0a542c781d70c96184c2f782410fce1fa40968747219a076400a80aa83b3194469241d78b1e013c1e28443083e0e3422887e70fd21d1c86681d31a22005467041d390063f740c1812d09ca074a0dfc447037e106c02641bf810e154c22381bf0886144411280871f021f9c40180f3009a163c0ea817d002a40fc5f741d59fba060c1fb81d38bde41cc13f417d883e0e340968bfe81e73e043f487470fca1f4c3f387c9078200ac07990b5073e12040be41bd837a212a079c02b01e6435a0e7c1c514f104860908b188397155c2a68df88007000c00441c99e86055a0dec293053e2d7c3a741bb89c234aa0bdc653196d05c665a8149809a375a0a2cc8b009a360a095d0b5073e02240eb87428007051400181488243086c8454003810e000c0bd400ba1b6165c80e849508f604ac7bb4003804a405c1f686550bf6)) (q (ReplayFast.packedGroup 6 0xeac001802d0196394413a882a805b013c1df882b0756000c1e2802d009a030413a8e50809b16345f1402d809e0efc41583ab00060f041e2801701420134041858d005a035c6034083831a09d429f405ba2d6013e02d804f001a005c1d5800300220634041803314d2032c6508c6307de1f2c3f4815f03a63e02041c00d0756000c008805b009e005c0458ca102e24094631405b809e0eac001800d0502004402d828317c5016e006804f0756000c02d8011050600a4133817b21ad016e00882831915013e1d5804f0005016666e8cdb02723362018c3ef0f8e202c018404f809e016c02c81cd001a059c1418055018e366c04481150e861f6c018c74d0fa600c202cc05b009e07340508017010605f46cd8d0700b2375a041c0a1001a005c5348082809f013c02d8283083e44342268653026a3672027c05b0c36013a038c0710a62194c05c404f80d6005c04b804f036e028404c805980aa0e3402c409780d6022a02dc00d031a016c29f8283052d016e006818d016a106c00b805b0066032c14b809681730fbc684405b80b630ea05ac00d1446005c02d808b187501660768058805b0e346128be3005a0874425805519d9026605a8c8a810300b405c404f97f2407c66d402f8182395a006c00d010200bc1d580030132013c8b58d22809f395c06580c122d6300463690a7009e031c69240998012395c06580c10506107c648809181ae0e3402a883b0e9e1dbc0968e9b050a044461440858aa6021a006c3ab000600bc04c800d0122348c20c803f010a31c2048c091001b00240408099005e0a0c1d58003071a022c6b7800d19223bc4003400d843a00b406b87db0fce0034023888681330eac00181cd005e026405e80d50196384469140d59a46301c6878055018e045403e8b4d1a5e1f6c0dd40bd813202460178091202e344204cc3ab0006020404c80bd0196047a05ec80701ae0154063841f071a0a0c425874f0ea21dbc09687471d360a1405e800d004e315205ec07d017a2c5c6cb8b7509c102f658884e118a10266040802f01ae015420f838d10961d3c3b7812d1d360a140a78d6e810302040178099002e0eac00180bd22d6005c67840bd9cae030462f4099802e00bc02a80c722d633cc8538cf081030eac0408002810b03048494081810200bc04c80bd002e021205ec017202e338204cc081005e005c04280918506022a042ccf118c60304708408190961d343f281c2809b2fc41418bf8805f0eac0178002808300cc05f841b03260262018cf111c423b6c83e835b04aa04740d386630ef500be0188225002e107c223838d005e013c0158041009a02141f787c70fa21f2c3e9874b0fd240843b9907100e63e043568117026e094c2a8853118e206240404085888e013405a8c628083107c01581cd009e0e347ee8e570306030402083ef09061f1c3e88bcb0fa61d2c0b090210ee641c403985510d5a045c09b8253010214c404890a718e502061f787cd0f321bb43e38e170906139406b876d1ae63a6c28680fb218e1b2c34586e28083089405a80170122429c632402f8062002400b8fdd1cae060c06080cb083e2fbc01783ef09061f1c5c58bcb17be001c4fb864b0aba30ca018c031008201ac1cc844701020fbc3e8874b011601346878b1718e102060358399002e022c6614041883e0e3402083ef0906035c6b987c71e6e385c2b54041839a005c2238081009a318c66d8091028201040b0408180d60e64045403181022a2c223804d002e00c2040c0bd010231ac0428ad502c9021600b8c5e810303541fc815f0ab601f40658033002e0a7c5998081010a2a744e940d5802e016a05ec0bd000e005c06a8c5920a21f6a06ac0170a8a06cc62f40bd82b6001a05cc84b043a33b205ac02b0a62212c85a839f0ea21d3434687470fae1f9405c906081170eac00180170106022c614801119c235bc013821d04ce105c06b8d1081170eac00181cd002e00c404883ab0006005c015804f0022030420d80710ca6022c66f83ef09061f1c3e887cb0e961fa483880730fb604bc1328d790fa61dcc2d0841f204201c4325807d071a17ec222813f1d4a419414d84dd068e1b5c3d985f70b5220943fe849b08d2198406c858117523cdc14289da811700ac027841f071a38d4133821d05261d143a18747001a07043e487d3017a1fa42b990b520423e043ed86ad023213e47ef83788063107c1c68c1d08920304008807d083600c410e8bef07de120c3e387cd0f962e2c3cc87e90c961f6c00385b7001e011c04c872f0306035c604841b0bf6111409f906509ba00f427685811f522ac2041c1cd083e020c05a808b012201c432981bf0e8a1f241f78c66816b2f846308c87005a099c0ce90d6812300ac32890d704ce03d2045cbd917ba00b42418b8b0ca62f9a041c41b039a020c04587ab083e4434226864b03b2050a045c055071a2fc460f802d109606f410e874f0e9a17d400687e5187a035c3ed8c01027230e2041c38d00b600ac0418eaf0bea1d3c826810702c1020e0eb8f810aa2407c66f853107dd016e425805b0e9e408c5f6405b843a00c402a838d109606f43a787510e9a17dc2fc87c9001a1f5c3f283ef073a0b6c83e87db15ee404202ccf81008300ac298812a802f107c1d58003032202d442985eb02a2032c590841b0522005c1df83c11f72) (ReplayFast.packedGroup 6 0x44a40d88f3300063682025c04b0002193437880c113e502be08e804b80ea000400280af1b5210842a581cd000a030424c804b151630ca025c2250ca60f1c13389ed024220444f289cb0992012c26582ef13e226e434389d6815f00bc6bc4001800201d2030c267015d014e15080458bea045c1ba4001800201f4022800500a6018408f8c8880c3001403e80450002014c32682a700c2032c15989d480c3108c01687e70fca1e543a68fa506ea308a029cdd31b3232cc3298551084a000c2278de50fd227743a38c53078e2c5a005d0971f490006005807d008a000432684210a96113c3f3879506ea3212000c6f10c9a10842a5841b054e000c091844f0fce1fb43f288030f921e8c407874d0fbe03ec3178ad91c7e1aac2b383f7034a068c00080530a4216ac41288270ffa0182091c64d054e345c8678d110fca288c3a68fa51851002e2a5807d008a0014329800b19460014646838b0006433c65387e713ba0f543e48be5078e099c85a83ef13ca2b74549847b18ca08141058031010604342f7823680172e740018d791b522e846d9800b13ba30ca08fcbbf029501860018837093a01841d086650dbe15c43dc86110522442a08ec64d02330e2c0464117905e18ba046c5f5006101160b1808d1fba106c00289cf1cae080c14a90bf1d2e011435786930b1e1fba045c08b020101163c98045022e1cac38c8aee822f01143c98ad70e222b4a08ac405160904460e5900e821310b41dd4107852a0f7a07dc64f176903de2778406800b429c0024015828e005454840ed88362aaa06fc9df08f1035685f8560817b175405e406580ca129418a40c795a20df4573870d159902f612f82af0c8902d61b8836d0c8901163c98e6115c61c4c5654005800a01d201ac18b01dd001600280c7006a35c2014c133009228da002c035000a031c0148c2a807b11ec05a402980fa011420d85fb08820404276803d005200d4063865520ca160455881090d3a054c64980bd1b4101160148035018e011205ec3c7203d02d606a87da808b324c0038b8316fe002c00dc2831b41002e00d800a8053031c01a800518560a0c063803501ea00a420d81391b42344c1e3826702c6154432981b31dda338c5768499010d00a614180c7006a001461585fb018e00d4222841b027e03d4014865504ce106c6d08c470ae2022c5584029818e00d40028c2b006a0044022841b027e13cc27a80c700fa137422285fb00521954832858115621b7c6d08553078e01ec8558ce308f6049a051c43d0bf619542d98b0481333b4c8928348810700ec20d8ed90a2a026a03fc067012100d632a8083006a106c7ec843d0bf63d6c2d9807f04ba0242041c41b1fb200d4031807f887a16cc14d83bd0dae11d201ac6550069017e01d818f1db100d621e85fb08363f642788b0c80471254290401b83421514144400b878e0e2c01480490a8a1f6c14487e70fd203b40d181a50f921d1c85a839f20c211f41348263044e037a002c075000a01f480582ab010602fc222901b006602f420d80570bf619548328157006a017c00d400589d201d404c800500fa002a002c0c7000a026432a8087195215841c286530169001604c808700fa031c212800b000a36240cf854d01f61d343f2844f0ca6363a002c09900fa0014005c3ed083619542fd8441020a00f4832810109da160455880230212056435e819320ba17b403f9084800b031c80b8099010e028c2128293000a0a7c07b8de6800b0fb404381071a260a7c0c3905f000a002a083c087033e0a4c10e829f20d21d3c401879520920a1c671833f02d1040e0498a268147106c2fd829f0526040c6e581051b9e347c1bd85570145040e0cf90690eaa1e8c68e8dce81f70a7c83440f781ee00b207ac2931ae103ce0c587868133031c06589dd110e281c02382611ae201d464984250cce0262077cefb100a05d206ac7e71006018201ac057006a04a40e440238bf6106c22081010caa419401e83ed0b020354558852902123e5c35e84d6803719542fd810100461b4436b801b0c1d035632a85fb007a160406a860e81b700a406d40d1833e0342075c42b06f602ba073c5711f81036e133883b1c361d44075806e812f0f0c04b40d986f615540f140d58dd23e5c33582168107106c041813e818f000c03a40bd817e048a05ccfdd0a2a395a05ac37b0aaa2b2a04cc29f052643ea011c4f7038e11dc01140979f8e1dc2048cafd0c85022e08d80ef0dd10226066848e8107111402b900b1dea00cc1f882ab02ee064c77881af038e008c23b80e6810300ac760839e80e312241d240618a8a35aa02dc0d9071d016602c8cba809f05b4788404d8766190a018d04d1f2500b63298baa802f14e426c86bd05490036172882480070eac001802d090a0eac001804d005a005c00683c5078203cc0178c3a801b005c0e6804d005a08940068011031a3f746508be302f603d200bc04d005a005c20f8031078a0f045f88c3b1fba06340488c00806300b4006818d1fba07340268017009e059c02a80c7006205fa027ccf117f20184038404d805a3bcc1df805a805b0eac0278003005a013404083c1077e00cc1f18c90810300b41d5804f078226fa026c02d0756013c001804d0782005c0048ce11ade01541c6808301ae0202041ca691a2101361e0844707562b92016c04f077e)))) (q (q (q (ReplayFast.packedGroup 6 0x19446aa401b888e00240028023005a192c00d802f003235b4328802d888e0024002802f003601dc01681191a9100b603b838b084a111c00480051a6e359415380450526208478f80f1027a1394271835d00a200b437b81a680ef111c2128009000a008c6aa806780ce3542031c48301e500f6005864d01f9007e00f8fa2805f006c0058ffb010d008615380208047047c005401b8016111c000401180462a6a005c0090022002c001801a804b13c4080400b8012002c1bf80111851008e5428a9e80430a84091400b8016002200bc6511d4e2722005c37f00fa002c01080090022111c0028e571fba02e451780d3031a005c0118ca319e634940988dd28047194401190cf000d005e0088447000a36a4008801700471f943a68fa51921005e22380d3087641fc1df84a321ce16c400b40218012004422380051b52002c008842300422e94008802f0195002e00880230016360c650829f0526099c02480ab16ad002e0088025190e111c0028d850ca217d407c85a100160f548734025802206e422380051b51008e0048011088e001481690cb0dea16840a18021004636143c7880f0fda032a011c3d50dea111c002814304ce111c00290cb0192374c6aa82930a9a433c3f687e50f461f7c16682990185008622380050049002e01290cb190e36046c28d870a96002a008c0090042000c0088c2a804300842238005002230ca010c0210ca20e2c046800680430084816844701a6395c00886510846303487a87e716163072010c011214a00841df90e71d761684023865108462f7c71f8b070ea900860108651084611343f387c900220fbc5f7402180fa02fa008c011007a000c22380051b66021c20d8003078e108c328907f00461f9c2b880211fba0a540c1807b00c6344c02f8ce280c70e2c042812e807b0044031803d0022000c1e38447000a329c29883ef19f602e480f8d8c807b0044031802b078e0e2c211865120fe00f40a640638006111c002802f1b660086001802b078e0e2c211865120fe008c5c587e70fda203c07a814880230084008803d088e001414883c70106326c29883ef19d500f601583c7088e108c32887cf1716120c148808318bd00860108011088e001401e802f00ee3f74017841b0522111c002805f1a92346c2a9858f0306018c09b84210add01de67587611a9100f62238005052635e2010c423078e41fc3f6880f0ca201e2008c011029e111c002807700420f1c01e844d0fca1d34060403d888e034c00283c7056600f414f83d513a500f63298447000a32e2010c447000a00841e38447000a00f422687e50e9a20f464d40c1888e20f4057c005193500f61e38447000a194c01e8c9b0a620fbc685403d82aa111c05c8083083639740c8803b0ca6192c01583c700fa00141ea8cb90a6242d41cf847b0ae2041c086810b0bda178c19780e10c563832008c14f0006111c0028011084204fc0034011888e00140a78011007a00ac1e3838b089a008c5c587e50d1a11f43ef80af0aa640b45d08b9d000e0f5401880c321920a641338f64815f111c057403d8c9640b401e4011829e018c21f83c7088e001424c90a50022050c06083bd10a212540ca81410fd604a20a7c02b078e0e2c211865120fe05360118b8b0fce1fb440781498f2a0dd434685f5029211b43db41498f2a0a8414681488297194c6f64149829217c43db862f0c5a1b242b18fb282931aa43558630802f156c0f581fd002e14ea0a2c1811819050e060834081cb0ef42e383b6817f10ec05f80e4828334b43b68d02827f40b46d941378716420c3f3812f900613941a5812c816f00fc20c843d079201944158aeb016d04ae0688512816f16242ce80b680e330340c58bee80cf433c3f2874d0552445c8004065879201c2007c3cb087620c4251855b15d6019c00781b5029a0192094c4210a8a148a01ec44702c600f4003400f8876156c41884a3105a003c767851c824731fc0028c8081ff32847ee8c868197108c87a90cf010e40b46a840bf87aa2baa04dc18909cd015e00c8dda80832a5c51e809313a100ce2218057083602fc7f58f571dee0fc402082b11e363cbc12d80fe80032a2c4ee80cb006601d4000864b0012106c04d82910246049e0018c928247109414f80cb110e0f9450340fd8a9603f2090c6f100a50006000811fa02e0022000c11f0012058c7fd8000823f002480b816300ea194c00480011de2001400180cb0566275414f82a1194d04765c88a0881fb03f42274117832a0bb207dcb4b02f102b62a680ac814b0344052406986160c240348128815b02b44e440c394ae06ac79940b180660b7a01ec0b10032163436f87c502a60efc01e40b1803202c4329807d018602c42f7854b131e00c2061c58d07460f8425f8f9f0d66178a00cc019000d008e01583c71af5006603a80190ca6152c000856100450066329854b0002021c061801901f504263f986fd0dae040207dc0c30de20004329854b000a158407d40fd8fda1f9440787df021103ee07e82a718ed030e00080af800a352200cc0191391008e1c28aed1595006621f80630de210842a587e5004600643ef82990b423ccc82c83bc8003001c00080748097137c1c5864f085a030a011c43f00c619342a5842d0de21fb43f28019101e1f7c2d08f4f077a0fdc0114001815e0004002804b0e06) (ReplayFast.packedGroup 6 0x3742b28172812f10bc01580d1170e04ac3a887d70e8e1d3c3e4861b1db6094c71a822880e30f0c6658cbd19fa061c8334061885e00ac2fd8067000a10dc8328413020201840388ccb16723c74133808d19ad01c62fd8005082610dc08084dd00ce0f9c05440618bf600142098437020213d4279804900ce41941e18ccb167233f4853806306f6335c1488060806b00c4002807b006a013401880710bf6001420984370202028c6a040718bf6001421b8067012d00d6018804d014200d41df82d2809b01340388031015a01dc0028413086e019c2fd8559171a313c1df83e917e62fac5f48fc7032e1dfc5fe818701b101c605680b5006201345fb8beb033e152426f80830efe2ff40389066816b00c40338005086e0f32058cf3d0009013602680ad8062001403dc43700ce00f2026c031000a104c033807b00ee15645c68c4f077e0fa40268c111806065c3b6404d800a104c0338b8d077e01343b8407b8062001405680b5086e01d42fd84130142033408080350146304201ac5fb000a104c21b810109ba01e42a1807500ce062c01a857100f6183c04980b102363e5c5768a52816b0efc1f483cf1886191c60840ad8062001405683e700f1023614a808c815b00c42a180050bf6019c21b84130202137442687c71002120c77d80e70a0d00c60188da6807b10540679132806300f40658030807b00c405a803d1a02030c26f83e70cb210dc6679141092a105452a80a919f100f605a80310186196421b803d205202fc26f8d62807b0f9c20a86250a8600f46ad8b5916b6358c52a842f09be125402d403d87ce10542418625026600a46f18df7015a29541bd84b5070a2862018c0b50062006c3ae8023085601ac15d80d2806302d400d8021085e00c401e801f01aa008c1ea8a55092a137c2a3805b89060e2c024883d01b61d3c3a888030f921edc2838efb00b6159206ac0b50036008421783c301a70fbc42187c6815310bc015838b00920f0c05487430f8e41841cf82610ae23b442f385ed0b4216bc35e90ad0faa1f643db87570bde119c0438101164e3dfa05fc3c301521dc205ac0bf187602fc05a80cb005d02d605f8c51016a311402a802f17f2120c4e280c3182d01361f3804c81971054063c6590b15030e06780c2809f035c0c28197009d030e32c8bc481830334822404d8ab210dc5c683ff0802013205fc3eb0065013602a842b0e9a1f4c7888e21032a0a6402640bd8206299a05cc19f20cd023e1e781fb082a10f432c85b314aa1d7456d84b302d618ac157808f0c8102d605c84e9187610f41e78415017a305c5fc8c570aaa02d462884a30ab22e3487386330c6a041429d8117180d02f620a855f019e42ba05cc4e9005d02d68a88f6e8163043c05e40af88220f72054c42b071a1ecc2f78fc681330f440fd85b30cb20b3c71785e280ff16cc03f9120812b17ec0028413086e040427a807700ce038c0c780990129020e21780670e9a1f7c054852505321bbc04140959ff202d404a40ad886e0f445cd40ab9fd23c42012c435004902967bf875a811b13cc27a85871859021e21780a4810b103408a408380ae3d7a02ec05d1b7101f63f1800480f716ec00240798446001203bc05d027101d670f800480cf195c00240638b0233a202ec4130009015e21b800480a3302c69b8d3d0092362a001c0031649011e0018c04808b000c584403d80062f4201bc00317a500ce00180748063000c5e6402f80063132016c0031b25008e0018dde8043000c6f7401f800637ca00ec0031ac1006e0018cfe8033000c625401780062fd200ac0031a5100460018c12801732bc001c00b002202c4001801500ad004600a8011088e02bc0044015802e0064328801f0016005405880110046324200bc0170033002c1688014802f0054223800b000202c41f684230022320c010803c802b111c00580090002106c1f68005010e005c4148f1500660a441308015000d005e0088126802b153415080168023006c0058019006e0284004807d088e0014000858f04f20fb41598a311fba0a5410f8eef048e00740098ed70442370c4dd90a91f2a3dcc13f85ff005a17a42de8ffb01ca044425a80150021006e2238009000a02840058019056609e42c7801b006e01f415383ed14623f7414a821f048e00740098eef04423b5c6e189bb1f2a09fc2ff802d0bd216f47fd80d50aa62a6c0a38aa6805b1af426384bb01bd006e0058019006e111c00480050002021c02e8ffb1fba0a5400d838b0b1e3b5c13c80131ee215844dd8dc3215209fc7b9864b0bde1fcc7868031018e359a00dc447001600040438ffb084a008c016806680330114017864b00360734050844700120014011800b008e014400c855300ee01741eb8079033e018c685856101f60e1457681ce80c710940314079888e0024002804500a200bc3258023003237e203bc0450006015e2238009000a36ca028c045005e000c0048447000a002c7fd814a808f0114017864b0006002422380050046002c6e68ffb00ad0116328802f803600bc022855300061094028844f0fce200c458800707e641240238447001200140058db319d6346c1eb80fa80a3111c0048005004636a2022c02f0006111c004800500163fec6d9402f805e10940d48553003500be00d800b015a0b440018d70805b111c00480050046)) (q (ReplayFast.packedGroup 6 0x3cf46fd40158026000c00a83c300660f9c007837b0aaa00cc2ac8001039a2b241718022802b00cc008804300023cf46eb4011802610ac1d58003009201ac0078001006610540508015003e00a40c58133205240f40138267004210d46ed803f00d200440128b4f09d5004601983db081a00cc20a8b8d16f210d42ac8ee70bde10ac1c6800f000202846e480170236007436d82b301ee3f8c25781951e2202ac3a7875306d61e140088a0c80430004010916b1b31009e007801300060124014802702663ad40374017807e0e9c00b8dc8805300540008d0a803f00540018511005d0056001800f000200a40008033002a340c79e8d06802b003c0098003031604cc0f3884d0efd004e0018049001e0004019801f002a00bc0188de51bea340c1e7818b0266009c0f387830e8e01bc13082671b32196c14a858f002500c60018015001e0004014c02919d500be000800f1bf200a4685401582c600c400f80070076000c024800f0002119c00a8753030e1e1468d80e3005d00c600f80070916124401980030092003c0008415228212540b18015030e00245d18b9f1b66346c7e68433079e0ed42d880a4805f067c00a854f03063c2a010c001001e33cc0148dd2803f00cc2ac8001082a008400f84a31e7a37a2010c0330002008479e8d2e80470a7c5564021801e00841bd8555165500860198559000237b45748dfa803f10d401284f1061a007429b40038142000415980030066003c0e68385019a0a7c57689d0803b13bc36a8100801f003c01980cf0a5a002200dc0cf0a59003e004801f00663cf48ae800f003a0a9c21885f50036193c028805301921bc460a401b80360e2c6ab400f8066007c00e85950042343401182951fba163c79e865b001e060c30885430dbe0a9c017874f1faa3e9460a402f917e3432011cd0d09ca354c00f8431003a00ba010c0330b2a007c00e802109be008c6a98431005f0e2c7ed8c1680470084288803301420004159859507ce007c00e82950b1e196c02f800f19d218447d885430bfa17fc3f986e91cfa1af42c98f8f0bc609c42de83b7092a137c21882a7004600b632786f11565008e60d8d5716c22d9402d8cd0804300cc0048f3d000d007601980391e92008400e8d40804300cc01c801f8002352200ec0330b36058c00384df0189006e6b382c11a79003e1f3800e80270474009401989be327200bc56d1f39005605c8fe71fc1004615e81de801f104c6d6865b0b1e3eba001cc33000300c400880010abe02ba000c031000a02ec0088003001e008c0008016800700140108003000a0054008803100020f8400c90b90035006604d802e800700c400880030882029c0d684f11dd21382001c0310022001400c8021006e02ec011842f007e1064140843d079207ec03280b7005e37240168049091a099c300809d1efe16e40014019806200440028281002f00bc09a916b005900460088031006610440634011806200441ed803110561634004401180623f5c0088017000a007200bc005002e001401040178052006a008c031003e10f41e48aeb09d200440228019002e00fc20c8dc91056062c032847b091a057404e88011c2e1344023401f800a0074002801b0042008c00f818b033e03647f38f10806300c401a90f70065000e00280a1053e000c87d864b012100d600480051e7a013c69f8009009e00c4050804d13d600d2030c38515da02f202cc58701d9013e02780cb0065013e018804f001217ec0028413086e0404050804d038a019c03590a707ce023c1c280850b4216d402c80611a6e2c046ac4061809210bc04387510fae2e3c6a04059800e2bb403c85430bf6001420984370202137403580a1085e067c233808314ee1d4c3bf880d03ca149403686ef14ca27bc03e405587163d9a027c009000a019c21b83cd181a001421b80310142013403383cd028a00d600385fb000a104c21b810109ba2bb41f38034809b00ec02f8295012900d603c8543033e020c7a34031806a02c401840358062001403d803519c2013401a80310bf6019c002843720ca104c080804f1aa201540518d4c80ab10bc5a98049071a201c686808d01b634ca027c04d006a00c42fd8005082610dc080806720ca00a402780a31b95013e5d884dd00920e34215804f1a42023406d8d80809b00c40268035000a104c0338b8d07d201540928c0e80ab00c400280350826019c0268b8d07d215646278c3700aa10ac03b8c01207a2fc2026c0350062001421b8067009a0f345f8404d8062001421b8067007a00d4018800500b201341f483cf186d013602c80350062001421b8075019a30dc61c8c0f187e45440c5804c80b300d40188005086e019c2fd842b00aa01641df83e9022630e460786ef1fc2067c26f854908bd016601a8031000a01d40668c39181e30fc7f0818b1fce02e2026c77f017100d601880b10062001403d8035009a00c40028413086e019c2fd8061199a040402c8cc1032e018c0518cf680c700ac21583c3170a2e1c2b8826701da336202cc5fb000a104c21b8101167e012403390650c36059c27984f5011a016413380a300c6341467b829101d5018601a804d006217ec0338005086e028403f842f005601241c58061025603443a787510ea6200c3b787c90e8e1e140388097166e332c59d8cbd16323be40c3812d073e) (ReplayFast.packedGroup 4 0x186c15983e7070a00645768aa9154a0e6c5514011800200e40144003802200cc8ae8f3d000500460008033082a186c1598bbb145e196c2c78f3d1f620054084802d002d0006019801b006600041f480330cb600cc00080c1086a001c14a8033004a10742fa83750f3601548ae801c800300a400083751c9a1e74150829104ce0324165864f15da008a000c02701260a54019801122ba0002008cf3d00260042013c295004a00cc01483750f2e1d1c8ae8d4b003a38d400f4003804e005400180168027012c0094039a22200ca000c00101fd00de0008a82806b000462d40318002317a017c001193500ae0008c6a805300045ef40278002321a012c0011909008e0008c8280430004659400b8002002a00fc001192500760008c908033000463b40178002329200ac001193d004e0008c8e80230004644400f80022c7a001c42d000500365408c310081000e3278120800300cc0048f3d000e003c0cf800108622b643a9880d0032058a000c00f002a00040cf80068003000c000800d04ce004c1e1802b1e223adc5c2874f106a158c3e4881f073a1f842408578800300cc0088043000236a2006c0130856000c024800f00560f0c0408b8700e63c740cd87450e861f243a687d3073a38845c78f0108fa0a8c2b1800d0b5100560198001002a))) (q (q (ReplayFast.packedGroup 3 0x404480048007000c00380110002001420d80c68027000479e80048023000c00080051e7a0082005c06700ae000401e8004800700040178001000a015c0338003001600f401a400b8002001487b80188007000c0e68037009a00c2001c1cd0002000c002c0050015000e01880030a22003402681c5214e0094015829303320182006c001005d000e0008575005d000601980010022000c006801b0c360acc00c80250062099c149813305422734540831314150036000841b0076027c0c1803321ee000c30d82b30072004400c802504ce0a841498aed0019000e000803306ce000c2c78ce90cb618443678f970542) (ReplayFast.packedGroup 2 0x4002803f02de00547cb805d0c1e0f6c2c28075012608e2009c013001a019c0088003002e0734010801b1fba15c401281cd038a00a4015800704ce04cc0c2819903a204ec1638a2a8043000c07481928037106c00685fb00ce2ac402b85fb0115005e006800b003100560008005083640ea008c001005e)) (q (ReplayFast.packedGroup 1 0x1374009810509ea13cc00a800b0052003c00c8007003a01642a4818b0c8e03bc1e185710132007a00ac00d00ae106c2fd8101002613cc27a806720ca) (ReplayFast.packedGroup 0 0x9006602cc20d8001000a000c008800d0bf6015c03390650202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28490 : (runProg 6 (evenMask 217) (s28490,get4 s28490 0) p28490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h30 h38 h46 h52 h54 h70 h85 h94 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z816,Z4925,Z816,Z816⟩,⟨(R u101 Z1892 101),Z6769,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u101 Z2738 101)⟩,⟨⟨Z186,Z4060,Z186,Z186⟩,⟨(R u21 Z1047 21),Z5313,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u46 Z2134 46),Z7080,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u57 Z2948 57)⟩,⟨⟨Z496,Z4356,Z496,Z496⟩,⟨(R u91 Z1379 91),Z5990,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2342 46),(R Z7284 u54 54),(R u46 Z2342 46),(R u46 Z2342 46)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z670 u69 69),Z4628,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z6498 u30 30) u94 94),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2568 116),Z7526,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z866 65),Z5049,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1960 37),Z6797,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2813⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5516,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2197 108),(R Z7134 u54 54),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z546 91),Z4420,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),(R Z6158 u54 54),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2403,Z7357,Z2403,Z2403⟩,Z3278⟩,⟨⟨Z739,Z4692,Z739,Z739⟩,⟨(R Z1737 u38 38),(R (R Z6527 u30 30) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,(R (R Z7688 u30 30) u94 94),Z2594,Z2594⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z5115,Z927,Z927⟩,⟨(R u101 Z1998 101),Z6848,(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2854⟩,⟨⟨(R u70 Z381 70),Z4212,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u24 Z1210 24),Z5693,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u108 Z2262 108),Z7183,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3105⟩,⟨⟨(R Z589 u44 44),Z4500,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u21 Z1461 21),(R Z6222 u54 54),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2434,(R (R Z7435 u30 30) u94 94),Z2434,Z2434⟩,Z3341⟩,⟨⟨Z770,(R Z4768 u8 8),Z770,Z770⟩,⟨Z1819,(R Z6589 u54 54),Z1819,Z1819⟩,⟨(R u116 Z2675 116),(R (R Z7725 u30 30) u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3988 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5185,Z989,Z989⟩,⟨Z2060,Z7043,Z2060,Z2060⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z434 65),Z4284,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5829,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7238 u30 30) u94 94),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u46 Z3170 46)⟩,⟨⟨(R u108 Z610 108),Z4564,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1584 91),(R Z6345 u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z7465 u54 54),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3420⟩,⟨⟨(R Z799 u8 8),(R Z4858 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6738,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2693 116),(R Z7775 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z820,Z4939,Z820,Z820⟩,⟨(R u101 Z1898 101),Z6777,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2794⟩,⟨⟨Z191,Z4080,Z191,Z191⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5333,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z2145 108),Z7090,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z506,Z4372,Z506,Z506⟩,⟨(R u91 Z1384 91),Z5998,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7291 u54 54) u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3266⟩,⟨⟨(R u46 Z678 46),Z4648,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R Z6503 u30 30) u94 94),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨Z2577,Z7534,Z2577,Z2577⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z892,Z5066,Z892,Z892⟩,⟨(R u37 Z1970 37),(R (R Z6829 u30 30) u94 94),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2824⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4152,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5536,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2250 108),(R Z7144 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z560,Z4444,Z560,Z560⟩,⟨(R u27 Z1403 27),Z6177,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2409,(R Z7374 u54 54),Z2409,Z2409⟩,Z3282⟩,⟨⟨Z749,Z4708,Z749,Z749⟩,⟨Z1763,(R (R (R Z6531 u30 30) u94 94) u128 128),Z1763,Z1763⟩,⟨(R Z2616 u52 52),(R (R Z7695 u30 30) u94 94),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z5124,Z933,Z933⟩,⟨(R Z2032 u38 38),(R Z6855 u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z2858⟩,⟨⟨Z388,Z4232,Z388,Z388⟩,⟨(R u24 Z1219 24),Z5710,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 Z2266 108),(R (R Z7191 u30 30) u94 94),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z595 108),Z4516,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6250 u30 30) u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u46 Z2439 46),(R (R Z7442 u30 30) u94 94),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3355⟩,⟨⟨Z774,(R Z4788 u8 8),Z774,Z774⟩,⟨(R u108 Z1846 108),Z6594,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2680 116),(R (R (R Z7732 u30 30) u94 94) u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3633⟩⟩,⟨⟨⟨Z139,(R Z4008 u8 8),Z139,Z139⟩,⟨Z1003,Z5223,Z1003,Z1003⟩,⟨Z2064,Z7054,Z2064,Z2064⟩,(R u121 Z2931 121)⟩,⟨⟨Z459,Z4300,Z459,Z459⟩,⟨(R Z1330 u30 30),Z5851,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u37 Z2294 37),(R (R (R Z7245 u30 30) u54 54) u94 94),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨Z621,Z4580,Z621,Z621⟩,⟨(R u91 Z1591 91),Z6362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2503 57),(R Z7486 u54 54),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3437⟩,⟨⟨Z804,(R Z4869 u8 8),Z804,Z804⟩,⟨(R u108 Z1862 108),Z6748,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u116 Z2697 116),(R Z7794 u54 54),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z824,Z4988,Z824,Z824⟩,⟨(R u101 Z1932 101),Z6784,(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2801⟩,⟨⟨(R u70 Z285 70),Z4096,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1095,Z5366,Z1095,Z1095⟩,⟨(R u108 Z2159 108),(R (R Z7118 u30 30) u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z510,Z4388,Z510,Z510⟩,⟨(R u91 Z1389 91),(R Z6020 u54 54),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,(R (R Z7343 u30 30) u94 94),Z2382,Z2382⟩,Z3270⟩,⟨⟨(R u70 Z708 70),Z4660,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6515 u30 30) u94 94),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2581 116),Z7541,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z5073,Z901,Z901⟩,⟨(R u37 Z1974 37),(R (R (R Z6836 u30 30) u54 54) u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2831⟩,⟨⟨Z333,Z4172,Z333,Z333⟩,⟨(R (R Z1196 u85 85) u88 88),Z5568,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2254 108),(R Z7164 u54 54),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z570,Z4460,Z570,Z570⟩,⟨(R u91 Z1423 91),(R (R Z6190 u30 30) u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R (R Z7400 u30 30) u94 94),Z2420,Z2420⟩,Z3319⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨Z1788,Z6550,Z1788,Z1788⟩,⟨(R u116 Z2623 116),(R (R (R Z7702 u30 30) u54 54) u94 94),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z941 27),Z5136,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6875 u54 54),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u24 Z2869 24)⟩,⟨⟨Z397,Z4252,Z397,Z397⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5737,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u108 Z2270 108),(R Z7201 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z602,Z4532,Z602,Z602⟩,⟨(R u27 Z1554 27),(R (R Z6306 u30 30) u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u46 Z2449 46),Z7448,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3385⟩,⟨⟨Z780,(R Z4815 u8 8),Z780,Z780⟩,⟨(R u116 Z1850 116),(R Z6619 u54 54),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2685 116),(R Z7760 u54 54),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3641⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4024 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1019 116),Z5245,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u121 Z2093 121),(R Z7065 u54 54),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2935 121)⟩,⟨⟨Z472,Z4316,Z472,Z472⟩,⟨(R Z1355 u94 94),Z5871,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2317 101),(R Z7254 u54 54),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨(R Z643 u5 5),Z4596,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1598 91),(R Z6390 u54 54),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2541,(R (R Z7513 u30 30) u94 94),Z2541,Z2541⟩,Z3445⟩,⟨⟨Z808,(R Z4898 u8 8),Z808,Z808⟩,⟨(R u37 Z1879 37),Z6754,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2712 37),(R Z7815 u54 54),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z829,Z5003,Z829,Z829⟩,⟨(R u101 (R u70 Z1938 70) 101),Z6791,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2805⟩,⟨⟨(R u70 (R Z295 u69 69) 70),Z4112,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1148,Z5421,Z1148,Z1148⟩,⟨Z2188,(R (R (R Z7125 u30 30) u54 54) u94 94),Z2188,Z2188⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z528 27),Z4404,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),Z6110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,(R (R (R Z7350 u30 30) u54 54) u94 94),Z2389,Z2389⟩,Z3274⟩,⟨⟨Z728,Z4676,Z728,Z728⟩,⟨Z1712,(R (R (R Z6523 u30 30) u54 54) u94 94),Z1712,Z1712⟩,⟨Z2585,Z7559,Z2585,Z2585⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z914,Z5085,Z914,Z914⟩,⟨(R u101 Z1988 101),Z6843,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2840⟩,⟨⟨(R Z349 u69 69),Z4188,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u24 Z1202 24),Z5596,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2258 108),(R Z7172 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z582,Z4476,Z582,Z582⟩,⟨(R u91 Z1427 91),Z6198,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,(R Z7408 u54 54),Z2430,Z2430⟩,Z3327⟩,⟨⟨Z764,(R Z4747 u8 8),Z764,Z764⟩,⟨Z1814,(R Z6560 u54 54),Z1814,Z1814⟩,⟨Z2632,(R (R (R Z7709 u30 30) u54 54) u94 94),Z2632,Z2632⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z971 91),Z5163,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2056,Z7037,Z2056,Z2056⟩,(R u116 Z2891 116)⟩,⟨⟨(R u1 Z415 1),Z4268,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5750,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2274 108),Z7210,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z606 108),Z4548,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1566 27),(R Z6337 u54 54),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2466 108),Z7456,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3403⟩,⟨⟨Z789,(R Z4837 u8 8),Z789,Z789⟩,⟨(R u116 Z1854 116),Z6731,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2689 116),(R (R Z7767 u54 54) u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3651⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4040 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1031 116),Z5261,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2112,Z7072,Z2112,Z2112⟩,(R u121 Z2942 121)⟩,⟨⟨Z481,Z4336,Z481,Z481⟩,⟨(R u27 Z1365 27),Z5972,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 Z2330 46),(R Z7262 u54 54),(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3251⟩,⟨⟨(R Z665 u69 69),Z4612,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u24 Z1623 24),(R Z6398 u128 128),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R Z2563 u52 52) u54 54),(R (R Z7520 u30 30) u94 94),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3460⟩,⟨⟨Z812,Z4909,Z812,Z812⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6761 u54 54),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7848 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z817,Z4930,Z817,Z817⟩,⟨(R u101 Z1894 101),Z6770,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2740 101)⟩,⟨⟨Z188,Z4064,Z188,Z188⟩,⟨(R u21 Z1053 21),Z5316,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u46 Z2135 46),(R Z7081 u128 128),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u57 Z2949 57)⟩,⟨⟨Z497,Z4360,Z497,Z497⟩,⟨(R u91 Z1380 91),Z5993,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 Z2345 46),Z7285,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z671,Z4636,Z671,Z671⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6499 u30 30) u94 94),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2570 116),(R Z7528 u54 54),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3789,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z878 u85 85),Z5059,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1961 37),Z6801,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2815⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4136,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1154 24),Z5532,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u108 Z2201 108),Z7135,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z550 91),Z4428,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z6160 u54 54),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,(R Z7359 u54 54),Z2404,Z2404⟩,Z3279⟩,⟨⟨Z742,Z4696,Z742,Z742⟩,⟨Z1759,(R (R Z6528 u30 30) u94 94),Z1759,Z1759⟩,⟨Z2606,(R (R Z7689 u30 30) u94 94),Z2606,Z2606⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,Z5120,Z930,Z930⟩,⟨(R u101 Z1999 101),Z6851,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2855⟩,⟨⟨(R u70 Z383 70),Z4220,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u24 Z1212 24),Z5699,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u108 Z2263 108),(R Z7185 u54 54),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R Z590 u44 44),Z4504,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u21 Z1467 21),(R Z6224 u54 54),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2435,(R (R Z7436 u30 30) u94 94),Z2435,Z2435⟩,Z3351⟩,⟨⟨Z771,(R Z4774 u8 8),Z771,Z771⟩,⟨Z1822,(R Z6590 u54 54),Z1822,Z1822⟩,⟨(R u116 Z2677 116),(R (R (R Z7726 u30 30) u94 94) u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3996 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z5190,Z992,Z992⟩,⟨Z2061,(R Z7050 u54 54),Z2061,Z2061⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4288,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5847,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7239 u30 30) u94 94),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R (R Z3180 u30 30) u54 54)⟩,⟨⟨(R u108 Z611 108),Z4568,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1585 91),(R Z6346 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),(R Z7480 u54 54),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨(R Z801 u8 8),(R Z4861 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u108 Z1859 108),(R Z6745 u54 54),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2694 116),(R Z7788 u54 54),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z821,Z4952,Z821,Z821⟩,⟨(R u101 Z1899 101),Z6779,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2795⟩,⟨⟨Z192,Z4084,Z192,Z192⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5341,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u108 Z2147 108),(R Z7092 u54 54),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z507,Z4376,Z507,Z507⟩,⟨(R u91 Z1385 91),Z6000,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z7292 u128 128),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3267⟩,⟨⟨(R u46 Z684 46),Z4652,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6504 u30 30) u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2578 116),(R Z7536 u54 54),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z5069,Z894,Z894⟩,⟨(R u37 Z1971 37),(R (R Z6830 u30 30) u94 94),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2827⟩,⟨⟨(R Z326 u5 5),Z4156,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1193,Z5538,Z1193,Z1193⟩,⟨(R u108 Z2251 108),Z7147,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨(R u27 Z1404 27),Z6178,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,(R Z7389 u54 54),Z2414,Z2414⟩,Z3283⟩,⟨⟨Z752,Z4712,Z752,Z752⟩,⟨Z1765,(R (R (R Z6532 u30 30) u94 94) u128 128),Z1765,Z1765⟩,⟨(R Z2618 u52 52),(R (R (R Z7696 u30 30) u94 94) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,Z5131,Z934,Z934⟩,⟨(R (R Z2033 u8 8) u38 38),Z6858,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z2859⟩,⟨⟨(R u70 Z390 70),Z4240,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5734,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u108 Z2267 108),Z7193,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z596,Z4520,Z596,Z596⟩,⟨(R Z1496 u94 94),(R Z6282 u54 54),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2443,(R (R (R Z7443 u30 30) u94 94) u128 128),Z2443,Z2443⟩,Z3359⟩,⟨⟨Z775,(R Z4795 u8 8),Z775,Z775⟩,⟨(R u116 Z1847 116),(R Z6598 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2682 116),Z7736,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R Z4012 u8 8),Z141,Z141⟩,⟨(R u24 Z1006 24),Z5235,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u57 Z2067 57),(R (R Z7057 u30 30) u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2932 121)⟩,⟨⟨Z462,Z4304,Z462,Z462⟩,⟨Z1331,Z5852,Z1331,Z1331⟩,⟨(R u37 Z2296 37),(R (R Z7246 u30 30) u94 94),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨Z624,Z4584,Z624,Z624⟩,⟨(R u91 Z1592 91),Z6364,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2516 121),(R (R Z7487 u54 54) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3439⟩,⟨⟨Z805,(R Z4874 u8 8),Z805,Z805⟩,⟨(R u116 Z1863 116),Z6749,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2698 116),(R (R Z7795 u54 54) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z825,Z4995,Z825,Z825⟩,⟨(R u101 Z1934 101),Z6785,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2802⟩,⟨⟨(R u70 Z287 70),Z4100,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5378,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R Z2168 u110 110),(R (R Z7119 u30 30) u94 94),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u121 Z2973 121)⟩,⟨⟨Z511,Z4392,Z511,Z511⟩,⟨(R u91 Z1390 91),Z6022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2385,(R (R Z7344 u30 30) u94 94),Z2385,Z2385⟩,Z3271⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4664,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6516 u30 30) u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2582 116),(R Z7543 u54 54),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z904,Z5074,Z904,Z904⟩,⟨(R u101 Z1985 101),(R (R Z6837 u30 30) u94 94),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2833⟩,⟨⟨Z334,Z4176,Z334,Z334⟩,⟨(R (R Z1197 u85 85) u88 88),Z5583,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u108 Z2255 108),Z7165,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨(R u91 Z1424 91),(R (R Z6192 u30 30) u94 94),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2425,Z7401,Z2425,Z2425⟩,Z3321⟩,⟨⟨Z759,Z4728,Z759,Z759⟩,⟨Z1791,(R Z6557 u54 54),Z1791,Z1791⟩,⟨(R u116 Z2626 116),(R (R Z7703 u30 30) u94 94),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z945 27),Z5138,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2047,Z6876,Z2047,Z2047⟩,(R u24 Z2879 24)⟩,⟨⟨(R Z404 u88 88),Z4256,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5747,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u108 Z2271 108),(R (R Z7204 u30 30) u94 94),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z603,Z4536,Z603,Z603⟩,⟨(R u27 Z1559 27),Z6310,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u46 Z2450 46),(R Z7450 u54 54),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3386⟩,⟨⟨Z783,(R Z4816 u8 8),Z783,Z783⟩,⟨Z1851,(R Z6620 u54 54),Z1851,Z1851⟩,⟨(R u116 Z2686 116),Z7761,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4028 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1025 116),Z5253,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u121 Z2096 121),Z7066,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z475,Z4320,Z475,Z475⟩,⟨(R Z1356 u94 94),Z5958,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2320 101),Z7255,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3221⟩,⟨⟨Z645,Z4600,Z645,Z645⟩,⟨Z1606,(R Z6391 u54 54),Z1606,Z1606⟩,⟨Z2551,(R (R Z7514 u30 30) u94 94),Z2551,Z2551⟩,Z3446⟩,⟨⟨Z809,(R Z4900 u8 8),Z809,Z809⟩,⟨(R u37 Z1880 37),Z6755,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2714 37),(R (R Z7816 u54 54) u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z830,Z5037,Z830,Z830⟩,⟨(R u101 (R u70 Z1941 70) 101),(R Z6792 u128 128),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2806⟩,⟨⟨(R u70 (R Z296 u69 69) 70),Z4116,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5424,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2193 u44 44),(R (R Z7126 u30 30) u94 94),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z529 27),Z4408,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1396 27),Z6113,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,(R (R Z7351 u30 30) u94 94),Z2392,Z2392⟩,Z3275⟩,⟨⟨Z729,Z4680,Z729,Z729⟩,⟨Z1726,(R (R (R Z6524 u30 30) u54 54) u94 94),Z1726,Z1726⟩,⟨Z2586,(R Z7564 u54 54),Z2586,Z2586⟩,Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3841,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z920,Z5103,Z920,Z920⟩,⟨(R u101 Z1995 101),(R Z6845 u54 54),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2841⟩,⟨⟨(R Z350 u69 69),Z4192,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u24 Z1203 24),Z5644,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 Z2259 108),Z7174,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z586,Z4480,Z586,Z586⟩,⟨(R u91 Z1428 91),Z6199,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,Z7409,Z2431,Z2431⟩,Z3331⟩,⟨⟨Z765,(R Z4759 u8 8),Z765,Z765⟩,⟨Z1815,Z6562,Z1815,Z1815⟩,⟨Z2639,(R (R Z7710 u30 30) u94 94),Z2639,Z2639⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z973 91),Z5173,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2057,Z7038,Z2057,Z2057⟩,(R u116 Z2897 116)⟩,⟨⟨(R u1 Z417 1),Z4272,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5751,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2275 108),(R Z7212 u54 54),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u108 Z607 108),Z4552,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1570 27),(R Z6339 u54 54),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2468 108),(R Z7458 u54 54),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3412⟩,⟨⟨Z790,(R Z4843 u8 8),Z790,Z790⟩,⟨(R u108 Z1855 108),Z6732,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2690 116),(R Z7768 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3661⟩⟩,⟨⟨⟨Z174,(R Z4044 u8 8),Z174,Z174⟩,⟨(R u116 Z1035 116),Z5285,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2117,Z7073,Z2117,Z2117⟩,(R u121 Z2945 121)⟩,⟨⟨Z484,Z4344,Z484,Z484⟩,⟨(R u27 Z1374 27),Z5974,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u46 Z2332 46),Z7263,(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3257⟩,⟨⟨(R Z666 u69 69),Z4616,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u24 Z1626 24),(R (R Z6494 u30 30) u94 94),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R (R Z2564 u52 52) u54 54),(R (R (R Z7521 u30 30) u94 94) u128 128),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩,Z3463⟩,⟨⟨Z813,Z4914,Z813,Z813⟩,⟨(R u101 Z1889 101),Z6762,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),(R (R Z7852 u54 54) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z818,Z4935,Z818,Z818⟩,⟨(R u101 Z1895 101),Z6771,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2790⟩,⟨⟨Z189,Z4068,Z189,Z189⟩,⟨(R u21 Z1060 21),Z5320,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z2137,(R (R Z7084 u30 30) u94 94),Z2137,Z2137⟩,(R u57 Z2950 57)⟩,⟨⟨Z501,Z4364,Z501,Z501⟩,⟨(R u91 Z1381 91),Z5994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2348 46),(R Z7286 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3263⟩,⟨⟨Z672,Z4640,Z672,Z672⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z6501 u30 30) u94 94),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2573,Z7529,Z2573,Z2573⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3791,Z35,Z35⟩,⟨Z883,Z5061,Z883,Z883⟩,⟨(R u37 Z1962 37),(R Z6803 u54 54),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2817⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4140,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1157 24),Z5533,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u108 Z2205 108),(R Z7136 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z4432,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z6162,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2406,Z7360,Z2406,Z2406⟩,Z3280⟩,⟨⟨Z744,Z4700,Z744,Z744⟩,⟨Z1760,(R (R (R Z6529 u30 30) u94 94) u128 128),Z1760,Z1760⟩,⟨Z2613,(R (R Z7692 u30 30) u94 94),Z2613,Z2613⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,Z5121,Z931,Z931⟩,⟨(R u101 Z2000 101),(R Z6853 u54 54),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2856⟩,⟨⟨Z384,Z4224,Z384,Z384⟩,⟨(R u24 Z1214 24),Z5700,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u108 Z2264 108),Z7186,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z591 u44 44),Z4508,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1470 u30 30),Z6228,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u46 Z2437 46),(R (R Z7439 u30 30) u94 94),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3352⟩,⟨⟨Z772,(R Z4777 u8 8),Z772,Z772⟩,⟨Z1825,(R Z6591 u54 54),Z1825,Z1825⟩,⟨(R u116 Z2678 116),(R (R (R Z7730 u30 30) u54 54) u94 94),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4000 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z995 24),Z5197,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2062,Z7051,Z2062,Z2062⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4292,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z5849,Z1307,Z1307⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z7240 u30 30) u94 94),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z612,Z4572,Z612,Z612⟩,⟨(R u91 Z1586 91),(R Z6347 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2493 57),Z7481,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3433⟩,⟨⟨(R Z802 u8 8),(R Z4864 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u116 Z1860 116),Z6746,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2695 116),Z7789,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3754,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z822,Z4977,Z822,Z822⟩,⟨(R u101 Z1901 101),(R (R Z6782 u30 30) u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2797⟩,⟨⟨Z193,Z4088,Z193,Z193⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5347,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z2157 108),Z7093,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z508,Z4380,Z508,Z508⟩,⟨(R u91 Z1387 91),Z6010,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7296 u30 30) u94 94),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3268⟩,⟨⟨(R u70 Z699 70),Z4656,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6513 u30 30) u94 94),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2579 116),Z7537,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,Z5070,Z896,Z896⟩,⟨(R u37 Z1972 37),(R (R Z6831 u30 30) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2829⟩,⟨⟨Z331,Z4164,Z331,Z331⟩,⟨Z1194,Z5544,Z1194,Z1194⟩,⟨(R u108 Z2252 108),(R Z7149 u54 54),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z566,Z4452,Z566,Z566⟩,⟨(R u91 Z1421 91),Z6179,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z7390,Z2415,Z2415⟩,Z3284⟩,⟨⟨Z754,Z4716,Z754,Z754⟩,⟨Z1773,Z6534,Z1773,Z1773⟩,⟨(R Z2619 u52 52),(R (R Z7697 u30 30) u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z935,Z5133,Z935,Z935⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6860 u54 54),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z2867⟩,⟨⟨(R u70 Z392 70),Z4244,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5735,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u108 Z2268 108),Z7197,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z598 108),Z4524,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z6284 u54 54),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2444,Z7444,Z2444,Z2444⟩,Z3382⟩,⟨⟨Z777,(R Z4799 u8 8),Z777,Z777⟩,⟨Z1848,(R Z6617 u54 54),Z1848,Z1848⟩,⟨(R u116 Z2683 116),Z7739,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3637⟩⟩,⟨⟨⟨Z161,(R Z4016 u8 8),Z161,Z161⟩,⟨(R Z1013 u52 52),Z5240,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u57 Z2070 57),Z7058,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2933 121)⟩,⟨⟨Z463,Z4308,Z463,Z463⟩,⟨Z1347,Z5869,Z1347,Z1347⟩,⟨(R u101 Z2313 101),(R (R (R Z7247 u30 30) u94 94) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4588,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1596 91),Z6370,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2519 121),(R Z7488 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3441⟩,⟨⟨Z806,(R Z4885 u8 8),Z806,Z806⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6750,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2699 116),(R Z7796 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z826,Z4997,Z826,Z826⟩,⟨(R u101 (R u70 Z1935 70) 101),Z6788,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,Z2803⟩,⟨⟨(R u70 Z289 70),Z4104,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u70 Z1140 70),Z5398,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2170,(R (R Z7120 u30 30) u94 94),Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z518 27),Z4396,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z6026 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2386,(R (R Z7345 u30 30) u94 94),Z2386,Z2386⟩,Z3272⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6521 u30 30) u54 54) u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2583 116),Z7544,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5076,Z906,Z906⟩,⟨(R u101 Z1986 101),(R (R (R Z6838 u30 30) u94 94) u128 128),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2837⟩,⟨⟨Z343,Z4180,Z343,Z343⟩,⟨(R (R Z1198 u85 85) u88 88),Z5591,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2256 108),(R Z7170 u54 54),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z577,Z4468,Z577,Z577⟩,⟨(R u91 Z1425 91),Z6194,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,Z7402,Z2427,Z2427⟩,Z3325⟩,⟨⟨Z760,Z4732,Z760,Z760⟩,⟨Z1812,(R Z6558 u54 54),Z1812,Z1812⟩,⟨(R u116 Z2627 116),(R (R (R Z7704 u30 30) u94 94) u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z954 27),Z5139,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2053,(R Z6881 u54 54),Z2053,Z2053⟩,(R u116 Z2886 116)⟩,⟨⟨Z406,Z4260,Z406,Z406⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5748,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2272 108),Z7205,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z604 108),Z4540,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1560 27),Z6314,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u46 Z2451 46),Z7451,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3388⟩,⟨⟨Z784,(R Z4822 u8 8),Z784,Z784⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6706 u54 54) u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2687 116),(R Z7762 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3644⟩⟩,⟨⟨⟨Z165,(R Z4032 u8 8),Z165,Z165⟩,⟨Z1029,Z5255,Z1029,Z1029⟩,⟨(R u121 Z2102 121),Z7068,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z478,Z4328,Z478,Z478⟩,⟨(R Z1358 u94 94),Z5962,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2322 101),(R Z7256 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3225⟩,⟨⟨Z647,Z4604,Z647,Z647⟩,⟨(R u24 Z1614 24),(R Z6392 u54 54),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2561,(R (R Z7517 u30 30) u94 94),Z2561,Z2561⟩,Z3447⟩,⟨⟨Z810,Z4905,Z810,Z810⟩,⟨(R u37 Z1883 37),Z6756,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7846 u54 54),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5039,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1958,(R (R Z6795 u30 30) u94 94),Z1958,Z1958⟩,Z2810⟩,⟨⟨(R u70 (R Z297 u69 69) 70),Z4120,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5439,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2194 u44 44),(R (R (R Z7127 u30 30) u94 94) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z531 27),Z4412,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z6115,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2398,(R (R (R Z7352 u30 30) u94 94) u128 128),Z2398,Z2398⟩,Z3276⟩,⟨⟨Z732,Z4684,Z732,Z732⟩,⟨(R Z1734 u38 38),(R (R Z6525 u30 30) u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2587,(R (R Z7565 u54 54) u128 128),Z2587,Z2587⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z5104,Z921,Z921⟩,⟨(R u101 Z1996 101),Z6846,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2850⟩,⟨⟨(R Z352 u69 69),Z4200,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u24 Z1206 24),Z5688,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 Z2260 108),Z7179,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z587 u44 44),Z4488,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1429 91),Z6202,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,(R Z7410 u128 128),Z2432,Z2432⟩,Z3337⟩,⟨⟨Z766,(R Z4761 u8 8),Z766,Z766⟩,⟨Z1817,Z6570,Z1817,Z1817⟩,⟨Z2646,(R (R (R Z7711 u30 30) u94 94) u128 128),Z2646,Z2646⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z5180,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2058,Z7039,Z2058,Z2058⟩,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4276,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5770,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z7213,Z2276,Z2276⟩,Z3155⟩,⟨⟨Z608,Z4556,Z608,Z608⟩,⟨(R u27 Z1572 27),(R Z6340 u54 54),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2470,Z7459,Z2470,Z2470⟩,Z3413⟩,⟨⟨Z796,(R Z4849 u8 8),Z796,Z796⟩,⟨(R u116 Z1856 116),Z6734,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2691 116),Z7771,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3663⟩⟩,⟨⟨⟨Z180,(R Z4048 u8 8),Z180,Z180⟩,⟨(R Z1036 u88 88),Z5293,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u46 Z2122 46),Z7077,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z2946⟩,⟨⟨Z485,Z4348,Z485,Z485⟩,⟨(R u27 Z1377 27),(R (R Z5986 u30 30) u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2336 46),(R Z7264 u128 128),(R u46 Z2336 46),(R u46 Z2336 46)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4620,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1629 u30 30),(R (R Z6496 u30 30) u94 94),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2565 u52 52),Z7522,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3465⟩,⟨⟨Z814,Z4915,Z814,Z814⟩,⟨(R u101 Z1890 101),(R Z6763 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u101 Z2732 101),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z819,Z4937,Z819,Z819⟩,⟨(R u101 Z1896 101),(R Z6776 u54 54),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2792⟩,⟨⟨Z190,Z4072,Z190,Z190⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5327,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2141 u44 44),Z7085,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z504,Z4368,Z504,Z504⟩,⟨(R u91 Z1383 91),Z5996,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z7290 u54 54),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3265⟩,⟨⟨(R u46 Z675 46),Z4644,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z6502 u30 30) u94 94),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2574,(R Z7530 u128 128),Z2574,Z2574⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z887,Z5062,Z887,Z887⟩,⟨(R u37 Z1969 37),Z6804,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2821⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4148,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1158 24),Z5535,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2222,Z7143,Z2222,Z2222⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4436,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z6174,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2407,Z7368,Z2407,Z2407⟩,Z3281⟩,⟨⟨Z747,Z4704,Z747,Z747⟩,⟨Z1761,(R (R (R Z6530 u30 30) u94 94) u128 128),Z1761,Z1761⟩,⟨(R Z2615 u52 52),(R (R (R Z7694 u30 30) u54 54) u94 94),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z932,Z5122,Z932,Z932⟩,⟨Z2011,Z6854,Z2011,Z2011⟩,Z2857⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨(R u24 Z1216 24),Z5705,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u108 Z2265 108),(R Z7187 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3116 57)⟩,⟨⟨Z593,Z4512,Z593,Z593⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6230 u128 128),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u46 Z2438 46),(R (R (R Z7441 u30 30) u54 54) u94 94),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3353⟩,⟨⟨Z773,(R Z4785 u8 8),Z773,Z773⟩,⟨Z1831,(R Z6592 u54 54),Z1831,Z1831⟩,⟨(R u116 Z2679 116),(R (R (R (R Z7731 u30 30) u54 54) u94 94) u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4004 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1001 24),Z5211,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2063,(R Z7052 u128 128),Z2063,Z2063⟩,(R u57 Z2929 57)⟩,⟨⟨Z455,Z4296,Z455,Z455⟩,⟨(R Z1329 u30 30),Z5850,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u37 Z2291 37),(R (R Z7243 u30 30) u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z618,Z4576,Z618,Z618⟩,⟨(R u91 Z1590 91),(R (R Z6358 u30 30) u94 94),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2499 57),(R Z7482 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3434⟩,⟨⟨(R Z803 u8 8),(R Z4865 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6747 u128 128),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2696 116),(R Z7790 u128 128),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,Z4986,Z823,Z823⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6783,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2800⟩,⟨⟨(R u70 Z284 70),Z4095,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5358,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z2158 108),(R Z7094 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z509,Z4384,Z509,Z509⟩,⟨(R u91 Z1388 91),(R Z6018 u54 54),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z7317 u54 54),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3269⟩,⟨⟨(R u70 Z702 70),Z4659,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6514 u30 30) u94 94),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2580 116),(R Z7538 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z898,Z5071,Z898,Z898⟩,⟨(R u37 Z1973 37),(R (R Z6834 u30 30) u94 94),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2830⟩,⟨⟨Z332,Z4168,Z332,Z332⟩,⟨(R (R Z1195 u85 85) u88 88),Z5567,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2253 108),Z7150,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z567,Z4456,Z567,Z567⟩,⟨(R u91 Z1422 91),Z6180,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z7395 u54 54),Z2418,Z2418⟩,Z3317⟩,⟨⟨Z755,Z4720,Z755,Z755⟩,⟨Z1787,Z6538,Z1787,Z1787⟩,⟨(R u116 Z2621 116),(R (R Z7700 u30 30) u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,Z5135,Z936,Z936⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6862 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u24 Z2868 24)⟩,⟨⟨(R u70 Z394 70),Z4248,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5736,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u108 Z2269 108),(R Z7199 u54 54),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z600 108),Z4528,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,Z6288,Z1553,Z1553⟩,⟨Z2445,Z7445,Z2445,Z2445⟩,Z3384⟩,⟨⟨Z778,(R Z4813 u8 8),Z778,Z778⟩,⟨(R u108 Z1849 108),(R Z6618 u54 54),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2684 116),(R Z7740 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4020 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1018,Z5242,Z1018,Z1018⟩,⟨Z2086,Z7063,Z2086,Z2086⟩,(R u121 Z2934 121)⟩,⟨⟨Z471,Z4312,Z471,Z471⟩,⟨(R Z1354 u94 94),Z5870,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2316 101),Z7252,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3211⟩,⟨⟨(R Z642 u5 5),Z4592,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1597 91),(R Z6389 u54 54),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2532 121),(R (R Z7512 u30 30) u94 94),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3443⟩,⟨⟨Z807,(R Z4887 u8 8),Z807,Z807⟩,⟨(R u37 Z1878 37),(R (R Z6753 u30 30) u94 94),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2700,(R Z7809 u54 54),Z2700,Z2700⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3776,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z828,Z5000,Z828,Z828⟩,⟨(R u101 Z1937 101),(R Z6790 u54 54),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2804⟩,⟨⟨(R u70 (R Z294 u69 69) 70),Z4108,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z5420,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2185,(R (R Z7123 u30 30) u94 94),Z2185,Z2185⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z522 27),Z4400,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,Z6102,Z1394,Z1394⟩,⟨Z2388,(R (R Z7348 u30 30) u94 94),Z2388,Z2388⟩,Z3273⟩,⟨⟨Z726,Z4672,Z726,Z726⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6522 u30 30) u54 54) u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2584,(R Z7558 u54 54),Z2584,Z2584⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,Z5077,Z910,Z910⟩,⟨(R u101 Z1987 101),Z6839,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2839⟩,⟨⟨(R Z348 u69 69),Z4184,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1199 u88 88),Z5593,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2257 108),(R (R Z7171 u54 54) u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3052⟩,⟨⟨Z579,Z4472,Z579,Z579⟩,⟨(R u91 Z1426 91),Z6197,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,Z7406,Z2429,Z2429⟩,Z3326⟩,⟨⟨Z763,(R Z4741 u8 8),Z763,Z763⟩,⟨Z1813,(R Z6559 u54 54),Z1813,Z1813⟩,⟨(R u116 Z2630 116),(R (R Z7707 u30 30) u94 94),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z5142,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2055,(R (R Z6882 u54 54) u128 128),Z2055,Z2055⟩,Z2888⟩,⟨⟨(R u1 Z411 1),Z4264,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5749,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2273 108),Z7206,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z605,Z4544,Z605,Z605⟩,⟨(R u27 Z1565 27),Z6318,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2455,(R Z7452 u128 128),Z2455,Z2455⟩,Z3390⟩,⟨⟨Z787,(R Z4834 u8 8),Z787,Z787⟩,⟨(R u108 Z1853 108),(R Z6710 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2688 116),(R Z7766 u54 54),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3645⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4036 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1030 116),Z5258,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u121 Z2109 121),(R (R Z7071 u30 30) u94 94),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z480,Z4332,Z480,Z480⟩,⟨(R u27 Z1364 27),Z5963,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2325 u110 110),Z7260,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3234⟩,⟨⟨Z648,Z4608,Z648,Z648⟩,⟨(R u24 Z1615 24),Z6394,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R (R Z2562 u52 52) u54 54),(R (R (R Z7519 u30 30) u54 54) u94 94),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,Z3449⟩,⟨⟨Z811,Z4908,Z811,Z811⟩,⟨(R u37 Z1885 37),Z6759,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7847 u54 54) u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),Z5048,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1959 37),Z6796,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2811⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z4124,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5457,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2195 u44 44),Z7132,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z544 91),Z4416,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R (R Z6126 u30 30) u94 94),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2401,Z7353,Z2401,Z2401⟩,Z3277⟩,⟨⟨Z733,Z4688,Z733,Z733⟩,⟨(R Z1735 u38 38),(R (R Z6526 u30 30) u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2592,(R Z7566 u128 128),Z2592,Z2592⟩,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z922,Z5108,Z922,Z922⟩,⟨(R u101 Z1997 101),(R Z6847 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2853⟩,⟨⟨(R u70 Z380 70),Z4204,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u24 Z1208 24),Z5690,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u108 Z2261 108),Z7180,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R Z588 u44 44),Z4492,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1447,Z6214,Z1447,Z1447⟩,⟨Z2433,(R (R Z7434 u30 30) u94 94),Z2433,Z2433⟩,Z3339⟩,⟨⟨Z768,(R Z4766 u8 8),Z768,Z768⟩,⟨Z1818,Z6572,Z1818,Z1818⟩,⟨(R u116 Z2674 116),(R (R (R Z7724 u30 30) u54 54) u94 94),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3984 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z980 91),Z5184,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2059,(R (R Z7042 u30 30) u94 94),Z2059,Z2059⟩,(R u57 Z2916 57)⟩,⟨⟨Z429,Z4280,Z429,Z429⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5772,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z7214 u128 128),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3158⟩,⟨⟨(R u108 Z609 108),Z4560,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1580 91),Z6342,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2479 108),Z7463,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3417⟩,⟨⟨(R Z798 u8 8),(R Z4855 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1857,(R (R Z6737 u30 30) u94 94),Z1857,Z1857⟩,⟨(R u116 Z2692 116),(R Z7773 u54 54),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3666⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,⟨(R u21 Z1044 21),Z5295,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u46 Z2124 46),(R Z7079 u54 54),(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u57 Z2947 57)⟩,⟨⟨Z486,Z4352,Z486,Z486⟩,⟨(R u91 Z1378 91),Z5989,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2341 46),(R Z7269 u54 54),(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4624,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z6497 u30 30) u94 94),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R Z2567 u52 52) u54 54),Z7523,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,Z3469⟩,⟨⟨Z815,Z4918,Z815,Z815⟩,⟨(R u101 Z1891 101),(R (R Z6768 u30 30) u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u101 Z2734 101),Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28490 ok28490)
