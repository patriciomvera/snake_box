import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s10925 : Store4 := (node (node (node (node (node (lf 57349) (lf 1876069) (lf 76973196804108) (lf 57349)) (node (lf 9961593105863866925062) (lf 16980590836) (lf 84669777575962) (lf 9961593105863866925062)) (node (lf 104464276177038) (lf 3162479) (lf 104464276177038) (lf 104464276177038)) (node (lf 9002857885867424759956) (lf 666607517949919240) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 2483101701) (lf 8121000009) (lf 693632415322816526) (lf 2483101701)) (node (lf 6641530511650192507012) (lf 3293453) (lf 6308986912) (lf 6641530511650192507012)) (node (lf 8412526040113556504708) (lf 15301640264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808193998979228) (lf 6936714436824497684488) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 9597689991) (lf 1639378441399468076) (lf 78072574083086) (lf 9597689991)) (node (lf 1269787) (lf 3309861) (lf 90168544165924) (lf 1269787)) (node (lf 128655344124076) (lf 9150621013826612281444) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449862223) (lf 5460875833932270125068) (lf 7449862223) (lf 7449862223))) (node (node (lf 92369178402948) (lf 16443547829) (lf 738671709057744916) (lf 92369178402948)) (node (lf 51129505521677) (lf 3244381) (lf 8590835804) (lf 51129505521677)) (node (lf 1564847) (lf 630578720930889736) (lf 1564847) (lf 1564847)) (node (lf 16846119067) (lf 76971988221964) (lf 16846119067) (lf 16846119067)))) (node (node (node (lf 155659) (lf 7315693605) (lf 6051198666989325418510) (lf 155659)) (node (lf 1204243) (lf 17114808566) (lf 84669778067482) (lf 1204243)) (node (lf 1351843) (lf 3309935) (lf 1351843) (lf 1351843)) (node (lf 1466519) (lf 693629111553441800) (lf 1466519) (lf 1466519))) (node (node (lf 106501) (lf 1621361843396968520) (lf 78072573591566) (lf 106501)) (node (lf 10268893331) (lf 3244303) (lf 7248527392) (lf 10268893331)) (node (lf 15503515811) (lf 774704902646890524) (lf 15503515811) (lf 15503515811)) (node (lf 6778691657) (lf 846751502910849032) (lf 6778691657) (lf 6778691657))) (node (node (lf 1171591) (lf 111830139851395718072385586) (lf 78072708317198) (lf 1171591)) (node (lf 981886983818403986) (lf 3195205) (lf 103360401997884) (lf 981886983818403986)) (node (lf 59927477723173) (lf 135798813589512) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820755) (lf 6936615359831718608908) (lf 6241820755) (lf 6241820755))) (node (node (lf 1155085) (lf 2089207) (lf 846758102396534804) (lf 1155085)) (node (lf 51131384569877) (lf 3162463) (lf 51131384569877) (lf 51131384569877)) (node (lf 1417385) (lf 5460875831733246869512) (lf 1417385) (lf 1417385)) (node (lf 1567320846287716380) (lf 76974404141068) (lf 1567320846287716380) (lf 1567320846287716380)))) (node (node (node (lf 1335429) (lf 1892455) (lf 666610817424326670) (lf 1335429)) (node (lf 7748434236364146507923) (lf 3178761) (lf 90166262005792) (lf 7748434236364146507923)) (node (lf 55528894341157) (lf 3219847) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711622837) (lf 693629116653715464) (lf 16711622837) (lf 16711622837))) (node (node (lf 9463472261) (lf 7449976939) (lf 738668410522861582) (lf 9463472261)) (node (lf 1253401) (lf 3195157) (lf 8590819360) (lf 1253401)) (node (lf 11342766245) (lf 8486529186987256873000) (lf 11342766245) (lf 11342766245)) (node (lf 1884374) (lf 74773099675656) (lf 1884374) (lf 1884374))) (node (node (lf 9740205143286557491204) (lf 2023651) (lf 693635712649740308) (lf 9740205143286557491204)) (node (lf 51129505521691) (lf 3342661) (lf 103361341538364) (lf 51129505521691)) (node (lf 1548461) (lf 98416223698964) (lf 1548461) (lf 1548461)) (node (lf 1540295949585891350) (lf 639588120282644492) (lf 1540295949585891350) (lf 1540295949585891350))) (node (node (lf 94568470126724) (lf 8523833451) (lf 81371108982804) (lf 94568470126724)) (node (lf 103914386137229) (lf 3342687) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466515) (lf 639585920051429384) (lf 1466515) (lf 1466515)) (node (lf 12913148743045081579550) (lf 846753704350023692) (lf 12913148743045081579550) (lf 12913148743045081579550)))) (node (node (node (lf 89070240841860) (lf 6913040425) (lf 6051225688587089690638) (lf 89070240841860)) (node (lf 83418980732527781374738436) (lf 3178765) (lf 103360401735712) (lf 83418980732527781374738436)) (node (lf 99517145063587) (lf 125354929586206) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325083) (lf 74773099184136) (lf 12819325083) (lf 12819325083))) (node (node (lf 11074117765) (lf 1639378441399517284) (lf 846754802519474190) (lf 11074117765)) (node (lf 10268893321) (lf 3195163) (lf 846766898489557028) (lf 10268893321)) (node (lf 12416524425) (lf 1117018059967332424) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 74774039216136) (lf 876635) (lf 876635))) (node (node (lf 756688309476966532) (lf 1859763) (lf 81371242692628) (lf 756688309476966532)) (node (lf 18143888187405) (lf 3342667) (lf 103362683830332) (lf 18143888187405)) (node (lf 12684992653) (lf 103362683920444) (lf 12684992653) (lf 12684992653)) (node (lf 6376104027) (lf 666609717912698892) (lf 6376104027) (lf 6376104027))) (node (node (lf 94568470126724) (lf 70926889492573) (lf 81372451291156) (lf 94568470126724)) (node (lf 52229017165851) (lf 3244397) (lf 52229017165851) (lf 52229017165851)) (node (lf 101716973625493) (lf 639585922467348488) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504023779) (lf 76974404632588) (lf 15504023779) (lf 15504023779))))) (node (node (node (node (lf 155653) (lf 893029) (lf 76974404763660) (lf 155653)) (node (lf 9961593105864873598986) (lf 16980590780) (lf 738675007592628250) (lf 9961593105864873598986)) (node (lf 18144022470681) (lf 3211631) (lf 18144022470681) (lf 18144022470681)) (node (lf 1515699) (lf 666607518889443336) (lf 1515699) (lf 1515699))) (node (node (lf 73733) (lf 8120999977) (lf 738668406630514702) (lf 73733)) (node (lf 7822122132367603810436) (lf 3326221) (lf 7248511008) (lf 7822122132367603810436)) (node (lf 8412526040113757855876) (lf 138552693194836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 738665111853760520) (lf 12819325103) (lf 12819325103))) (node (node (lf 10134560903) (lf 69826438324271) (lf 78072708300814) (lf 10134560903)) (node (lf 85232590831888008332066826) (lf 3326269) (lf 90167202005028) (lf 85232590831888008332066826)) (node (lf 128655344107682) (lf 98415417753608) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989263) (lf 5682236762817187397644) (lf 6375989263) (lf 6375989263))) (node (node (lf 106507) (lf 16443416757) (lf 738671709997269012) (lf 106507)) (node (lf 51131384602653) (lf 3277149) (lf 7382859870) (lf 51131384602653)) (node (lf 1433743) (lf 630578721870413832) (lf 1433743) (lf 1433743)) (node (lf 68725718605853) (lf 76972122439692) (lf 68725718605853) (lf 68725718605853)))) (node (node (node (lf 9518673074317735018500) (lf 16376439010) (lf 6936642382528994508814) (lf 9518673074317735018500)) (node (lf 1812111379) (lf 3195139) (lf 84670986043418) (lf 1812111379)) (node (lf 15235063971) (lf 3506547) (lf 15235063971) (lf 15235063971)) (node (lf 2023575) (lf 6051225685288554807304) (lf 2023575) (lf 2023575))) (node (node (lf 2483200005) (lf 1621351947657871400) (lf 78072707809294) (lf 2483200005)) (node (lf 10671562903) (lf 3260687) (lf 7382745120) (lf 10671562903)) (node (lf 15503581351) (lf 1026913080728682536) (lf 15503581351) (lf 15503581351)) (node (lf 178126521434116) (lf 846751503045066760) (lf 178126521434116) (lf 178126521434116))) (node (node (lf 1237127) (lf 2056437) (lf 78073916276750) (lf 1237127)) (node (lf 1286173) (lf 3227973) (lf 103361341521980) (lf 1286173)) (node (lf 59926403915789) (lf 98415418376200) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 639588119074684940) (lf 7852499029) (lf 7852499029))) (node (node (lf 1206980094170578948) (lf 2023655) (lf 81370169442324) (lf 1206980094170578948)) (node (lf 51131384569869) (lf 3211615) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482931) (lf 5682236760618164142088) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 738667311950757900) (lf 12839492372788973043740) (lf 12839492372788973043740)))) (node (node (node (lf 1204359) (lf 135255434215590) (lf 666610817558544398) (lf 1204359)) (node (lf 1220629) (lf 3211529) (lf 90167201529888) (lf 1220629)) (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341499) (lf 738665108095631368) (lf 12819341499) (lf 12819341499))) (node (node (lf 10000343173) (lf 68726792478821) (lf 738668411462385678) (lf 10000343173)) (node (lf 18143619768329) (lf 3227925) (lf 846766896073637924) (lf 18143619768329)) (node (lf 12416524453) (lf 9150611973642008690728) (lf 12416524453) (lf 12416524453)) (node (lf 1753222) (lf 74774039199752) (lf 1753222) (lf 1753222))) (node (node (lf 9740205152082650513412) (lf 2023603) (lf 81370034733076) (lf 9740205152082650513412)) (node (lf 15944730714125) (lf 3162443) (lf 103361475756092) (lf 15944730714125)) (node (lf 1417357) (lf 135799619043348) (lf 1417357) (lf 1417357)) (node (lf 1761431) (lf 639588121490604044) (lf 1761431) (lf 1761431))) (node (node (lf 10470137988) (lf 17114816747) (lf 81371243200532) (lf 10470137988)) (node (lf 103364630364300) (lf 3514795) (lf 103364630364300) (lf 103364630364300)) (node (lf 1482805) (lf 639585920185647112) (lf 1482805) (lf 1482805)) (node (lf 12913288357382577569822) (lf 76972122931212) (lf 12913288357382577569822) (lf 12913288357382577569822)))) (node (node (node (lf 1089541) (lf 8121016393) (lf 693632414114856974) (lf 1089541)) (node (lf 83418980840616371656237074) (lf 3195149) (lf 103361341259808) (lf 83418980840616371656237074)) (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9224227824150620029082) (lf 74774038708232) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 11074183301) (lf 1639370194860933164) (lf 846754802653691918) (lf 11074183301)) (node (lf 10268876937) (lf 3277083) (lf 90166262464548) (lf 10268876937)) (node (lf 11745468579) (lf 1135032458745249864) (lf 11745468579) (lf 11745468579)) (node (lf 1486246157188972554) (lf 74774173433864) (lf 1486246157188972554) (lf 1486246157188972554))) (node (node (lf 83572078723204) (lf 9224480056518695862450) (lf 81372450652180) (lf 83572078723204)) (node (lf 33537319477269) (lf 3490135) (lf 7248527452) (lf 33537319477269)) (node (lf 12684992677) (lf 135802303545404) (lf 12684992677) (lf 12684992677)) (node (lf 6241869851) (lf 666609718046916620) (lf 6241869851) (lf 6241869851))) (node (node (lf 1171471) (lf 70926889492541) (lf 738675003700281370) (lf 1171471)) (node (lf 52229017165839) (lf 3260781) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996881045) (lf 666607513789169672) (lf 103915996881045) (lf 103915996881045)) (node (lf 15772459235) (lf 76973062471692) (lf 15772459235) (lf 15772459235))))) (node (node (node (node (lf 155655) (lf 7315693605) (lf 5682263785514463297550) (lf 155655)) (node (lf 10604372102) (lf 16980541628) (lf 84668704325658) (lf 10604372102)) (node (lf 1297054836638056472) (lf 3260783) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1564851) (lf 666607519023661064) (lf 1564851) (lf 1564851))) (node (node (lf 1409392645) (lf 6778593321) (lf 846754799298019342) (lf 1409392645)) (node (lf 7822230218758660702340) (lf 3162383) (lf 7382728736) (lf 7822230218758660702340)) (node (lf 11745435815) (lf 139653278580836) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 738665112927502344) (lf 12819226783) (lf 12819226783))) (node (node (lf 11208302727) (lf 13503584176538450182222) (lf 78073916260366) (lf 11208302727)) (node (lf 87421711769747) (lf 3350935) (lf 90167336222756) (lf 87421711769747)) (node (lf 1417261) (lf 135798813097992) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 639588115048153100) (lf 7449731087) (lf 7449731087))) (node (node (lf 122891) (lf 974935) (lf 738671710131486740) (lf 122891)) (node (lf 33537050976269) (lf 3293533) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953444521) (lf 630578722004631560) (lf 12953444521) (lf 12953444521)) (node (lf 1567320846287716436) (lf 76973061963788) (lf 1567320846287716436) (lf 1567320846287716436)))) (node (node (node (lf 1106053) (lf 15369781412) (lf 666610816350584846) (lf 1106053)) (node (lf 10134659219) (lf 3252619) (lf 846766893925957664) (lf 10134659219)) (node (lf 1859747) (lf 3252619) (lf 1859747) (lf 1859747)) (node (lf 9076653869361316282518) (lf 693629115579973640) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 172037) (lf 1621361843396739112) (lf 78073915768846) (lf 172037)) (node (lf 10671546515) (lf 3293455) (lf 8590704672) (lf 10671546515)) (node (lf 1384489) (lf 1035920280117641256) (lf 1384489) (lf 1384489)) (node (lf 178127595175940) (lf 846751503984590856) (lf 178127595175940) (lf 178127595175940))) (node (node (lf 1368199) (lf 2007267) (lf 78072708431886) (lf 1368199)) (node (lf 18143888236565) (lf 3260741) (lf 103361475739708) (lf 18143888236565)) (node (lf 59927477723149) (lf 135798813720584) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241820693) (lf 639588119208902668) (lf 6241820693) (lf 6241820693))) (node (node (lf 1206988890263601156) (lf 2039929) (lf 81371108966420) (lf 1206988890263601156)) (node (lf 103914386186389) (lf 3277151) (lf 103914386186389) (lf 103914386186389)) (node (lf 1532083) (lf 6051171642093026263048) (lf 1532083) (lf 1532083)) (node (lf 1567320846287667228) (lf 846753702068322316) (lf 1567320846287667228) (lf 1567320846287667228)))) (node (node (node (lf 1335431) (lf 8121016421) (lf 666610818766503950) (lf 1335431)) (node (lf 29139004497941) (lf 3227913) (lf 90167335747616) (lf 29139004497941)) (node (lf 88255274414891845003001860) (lf 138548666662936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107355) (lf 846751500763136008) (lf 12685107355) (lf 12685107355))) (node (node (lf 11074084997) (lf 59930565189677) (lf 738668411596603406) (lf 11074084997)) (node (lf 18143619751945) (lf 3277077) (lf 846766896207855652) (lf 18143619751945)) (node (lf 11342749833) (lf 9150620980841263448104) (lf 11342749833) (lf 11342749833)) (node (lf 1884294) (lf 74774173417480) (lf 1884294) (lf 1884294))) (node (node (lf 9740205152083657170950) (lf 2056419) (lf 81370168950804) (lf 9740205152083657170950)) (node (lf 51129237069845) (lf 3195211) (lf 103362683715644) (lf 51129237069845)) (node (lf 12684992677) (lf 103362683437107) (lf 12684992677) (lf 12684992677)) (node (lf 1761433) (lf 666609716838957068) (lf 1761433) (lf 1761433))) (node (node (lf 11543879812) (lf 17114816731) (lf 81372451160084) (lf 11543879812)) (node (lf 103364630315148) (lf 3309929) (lf 103364630315148) (lf 103364630315148)) (node (lf 33538661720085) (lf 639585921125171208) (lf 33538661720085) (lf 33538661720085)) (node (lf 12913288357382309134366) (lf 76973062455308) (lf 12913288357382309134366) (lf 12913288357382309134366)))) (node (node (node (lf 872488965) (lf 8121016361) (lf 693632414249074702) (lf 872488965)) (node (lf 83418980840616371656237060) (lf 3244301) (lf 103361475477536) (lf 83418980840616371656237060)) (node (lf 8412526040113757855906) (lf 11543314476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 95509714830349899516968988) (lf 74774172925960) (lf 95509714830349899516968988) (lf 95509714830349899516968988))) (node (node (lf 1105927) (lf 1639378441399517228) (lf 846754803861651470) (lf 1105927)) (node (lf 12416393365) (lf 3326235) (lf 90167201988644) (lf 12416393365)) (node (lf 102266259734690) (lf 1144039658134208584) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925339) (lf 74774173548552) (lf 1925339) (lf 1925339))) (node (node (lf 92368171745412) (lf 16712114357) (lf 6936714443421567451156) (lf 92368171745412)) (node (lf 51129505521685) (lf 3178845) (lf 7382745180) (lf 51129505521685)) (node (lf 12684992653) (lf 5239505895649074839560) (lf 12684992653) (lf 12684992653)) (node (lf 6376087579) (lf 666609719254876172) (lf 6376087579) (lf 6376087579))) (node (node (lf 9961448981879698046982) (lf 70926889361469) (lf 84668569616410) (lf 9961448981879698046982)) (node (lf 52228882915343) (lf 3309933) (lf 52228882915343) (lf 52228882915343)) (node (lf 134702859460773) (lf 6051198663690790535176) (lf 134702859460773) (lf 134702859460773)) (node (lf 15772475619) (lf 76973196689420) (lf 15772475619) (lf 15772475619))))) (node (node (node (node (lf 286727) (lf 827429) (lf 666610812324053006) (lf 286727)) (node (lf 11678113926) (lf 70927023726687) (lf 84669643849754) (lf 11678113926)) (node (lf 1297071879269629980) (lf 3285391) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1466535) (lf 666607520231620616) (lf 1466535) (lf 1466535))) (node (node (lf 2483134469) (lf 8120770601) (lf 78071499849742) (lf 2483134469)) (node (lf 7822230220957683957892) (lf 3211535) (lf 8590688288) (lf 7822230220957683957892)) (node (lf 15503532199) (lf 6346391615862070296604) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567457) (lf 738665113061720072) (lf 70922862567457) (lf 70922862567457))) (node (node (lf 1122439) (lf 13503584176538181550126) (lf 78072574099470) (lf 1122439)) (node (lf 837756402579759250) (lf 3178821) (lf 90168544182308) (lf 837756402579759250)) (node (lf 33538124849165) (lf 98415418245128) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981))) (node (node (lf 221195) (lf 2040055) (lf 846758100114833428) (lf 221195)) (node (lf 51129237020685) (lf 3342685) (lf 51129237020685) (lf 51129237020685)) (node (lf 1433769) (lf 630578723212591112) (lf 1433769) (lf 1433769)) (node (lf 1567303803656110108) (lf 76973196181516) (lf 1567303803656110108) (lf 1567303803656110108)))) (node (node (node (lf 1204357) (lf 16376438948) (lf 666610816484802574) (lf 1204357)) (node (lf 10403094675) (lf 3318163) (lf 90166127788064) (lf 10403094675)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (node (lf 12416622745) (lf 693629115714191368) (lf 12416622745) (lf 12416622745))) (node (node (lf 303109) (lf 1925227) (lf 738668410388643854) (lf 303109)) (node (lf 14429708439) (lf 3326223) (lf 7382859808) (lf 14429708439)) (node (lf 2751766537) (lf 1116985074618269736) (lf 2751766537) (lf 2751766537)) (node (lf 178127595274244) (lf 846751505326768136) (lf 178127595274244) (lf 178127595274244))) (node (node (lf 9740061028098481635332) (lf 2007219) (lf 693635708623208468) (lf 9740061028098481635332)) (node (lf 18143888236557) (lf 3293509) (lf 103362683699260) (lf 18143888236557)) (node (lf 1417381) (lf 135799216242702) (lf 1417381) (lf 1417381)) (node (lf 1761367) (lf 639588120148426764) (lf 1761367) (lf 1761367))) (node (node (lf 9887652997285959254020) (lf 136905708437688) (lf 81371243184148) (lf 9887652997285959254020)) (node (lf 103914386186381) (lf 3318163) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466531) (lf 6936615357632695353352) (lf 1466531) (lf 1466531)) (node (lf 12913288357382577635406) (lf 846753703007846412) (lf 12913288357382577635406) (lf 12913288357382577635406)))) (node (node (node (lf 1335443) (lf 6913040457) (lf 693632410088325134) (lf 1335443)) (node (lf 83417800140907063963435012) (lf 3326217) (lf 103360267517984) (lf 83417800140907063963435012)) (node (lf 88255274414894044026257412) (lf 10469572636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 138001394393243) (lf 74772964966408) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 10000375941) (lf 68726792478765) (lf 846754801445732366) (lf 10000375941)) (node (lf 10268893333) (lf 3162395) (lf 846766897147379748) (lf 10268893333)) (node (lf 101716168319113) (lf 1035953265466703944) (lf 101716168319113) (lf 101716168319113)) (node (lf 598025) (lf 74775381377032) (lf 598025) (lf 598025))) (node (node (lf 9740205152083657170948) (lf 1859795) (lf 81371108474900) (lf 9740205152083657170948)) (node (lf 51129237069837) (lf 3260747) (lf 103361475870780) (lf 51129237069837)) (node (lf 11611185293) (lf 103366106546236) (lf 11611185293) (lf 11611185293)) (node (lf 1745049) (lf 666609716973174796) (lf 1745049) (lf 1745049))) (node (node (lf 11544002701) (lf 2072701) (lf 81371243315220) (lf 11544002701)) (node (lf 18144022454287) (lf 3178861) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916265447589) (lf 639585921259388936) (lf 103916265447589) (lf 103916265447589)) (node (lf 7181475939) (lf 76973196673036) (lf 7181475939) (lf 7181475939)))) (node (node (node (lf 1409359877) (lf 6912811049) (lf 693632415188598798) (lf 1409359877)) (node (lf 99516339626131) (lf 3260685) (lf 103362683437088) (lf 99516339626131)) (node (lf 8412490009117514285188) (lf 136350985551916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 74775380885512) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 1006706695) (lf 13429788191944845590572) (lf 78071634558990) (lf 1006706695)) (node (lf 12416393353) (lf 3277089) (lf 90167336206372) (lf 12416393353)) (node (lf 128654538801314) (lf 1117019159478976584) (lf 128654538801314) (lf 128654538801314)) (node (lf 1917146) (lf 74775381508104) (lf 1917146) (lf 1917146))) (node (node (lf 92369178402950) (lf 16443547861) (lf 738671708923527188) (lf 92369178402950)) (node (lf 33537319477261) (lf 3195229) (lf 8590819420) (lf 33537319477261)) (node (lf 1433647) (lf 630578720796672008) (lf 1433647) (lf 1433647)) (node (lf 14698569883) (lf 693631310576697356) (lf 14698569883) (lf 14698569883))) (node (node (lf 9961593097067773902854) (lf 68726792364093) (lf 84669643358234) (lf 9961593097067773902854)) (node (lf 104464276209814) (lf 3342701) (lf 104464276209814) (lf 104464276209814)) (node (lf 6936804533563976614036) (lf 666607517815701512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15504007331) (lf 76974404648972) (lf 15504007331) (lf 15504007331))))))
set_option maxRecDepth 524288 in
private def p10925 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5fa0ccc1990279021e0a9808685df02ec02f41e583ca0142116c1c501f60a1c1168528801b00341864129802a04a40da42ad806a047a140c047036901fe17882af00fd09b600b80c8806300c403a422d855a0aac17782ed03e607d40dc81cf048a08440d8422982f6046a0c8c26d032208b4114812d04020472126c27f04620cfa0b1c0fb0ab105060ca8140810f058c03a800d010d030e0ed80d10185048e07181d90245084e018815900e904e60ec8297054a14a407d803d0a8904ae0db803f0a2d03160848195028502fe16782fd047102be1a8835308e6070c2098049018a02140da81b3010e04ac05781a5031a02fc09c805e818b0e1423981c30826012404381b5036e11bc23c847704f204ac06282130406093412a82810675113e227806a8097012c295456184ca0a62284c03b0a12048229bc03f0a6d157e067829e8abb01240d941a3840e0a32054c02f0345024605480908ab7081c10184328ab300fc0f280528aaf010c00c4265856e0a940e18264851b00a414644538052114c0d54555807e014a27fc1bd00f200440a140a18076028215dc03f05760a62279c4f303cd0496014829080b7016c02e81250171139614381f280ef057403b433f89fe01ba0f5c27f03d50c3e0ed830e86730b8c0f542e7857a0b9a19bc1ab05c6079a197c02501ce01aa14fc02900d508ce01481cd01ce01ac14c829d053e0a2407f84f1046606ba196c08f032a0322195c027040a139210ec049010d085610e832f065a0854195421d8672088c10e833686730cfc10c83388aa700340da455183b207a22a7c00100d5141e03680070a0d148600f85208a9b0074148c0e100d5079615d8290837706ec27881e48a9703dc03f4157803a055a272c23b09ca01b2131c1db0515096e131825a8107070c07d8082822706b416782d105820184089800700a513be2778112813f006404f81208a9301840294547805e08240d7454583e2073c0d9453f8a7e06aa2a1c03109d915060e684fb0a7f0b8c27c453d84f207b229dc2cd05a2083c0308099000a014229cc08b0a2914de0db80508a6b06dc184c03f005a148418484fb805a13ea026c04d042606c2082c0fb020914ce27881ba8a6303dc16d44eb808213aa05cc0bf01720632297c1c1051106060c7818085370a4c14d82e88a5b0a7407f82688a2b03e40ee80c282af036428a8520817b02f40ab423783b603dc11b80c2820b14a408282bf05550b5e05d82d68a5701340c64529838603ec03f452780fe139c035411f8212047a292c03f00a1148e0148203051b0a340354521816a014228fc26f05e9046604780a102320062131c0a104c6028a27bc20709ed147614582ea8a3704b40294519836e145a283c5070a05145e00e812f03460c2428145158a0e01aa289c0e7039a0a12288c1cd0131143e10381ac89f707340d544f983b2079a188c2d1054601aa0d1c207036e06b20cdc1a303350c3e04580d501850aee152807e846f0aec155807e846708cc0f54235839a00b411b823503d60b8c17a405980860162185c1d905b10c06073802500dd0bd60e681ae85e7076c14442e9803a01aa16dc03f00fd020601f808085af023c051426581fa0994162c00500fd0a1603182f4845706dc115426580ce13ea069c0d30509074613281d08187019c061408380ca020a03ec06500f901fe032807e80d7018c035406f80c601ba161c2c505850af616282bc855f0b14157428b86220a2a005c31100150b5617982da85130c3c14442d3861e0c0214bc30f05d10926185824883770b5c0dd428b85aa06ea144c2d30375002e145800a84d706dc1018023052d031613580c484d306dc27c425384d20a22048c171012106060b58180824f09ac093421384d6084a0c3c253030d0c1e02484ea860b0c14176c30705d90a0e0a7828286130b24149411f829e047a177c2ef0611142e014814b041213da021c0430a1514360a980768a1701140c64297835a0b2c11d4073806201ca030c2c5052d017e02f800d00c1048e13f81e8823b048c008811c85730c4415c4509802e0292283c29305370c4414d42e385c60c1c166419b82da066a186c015023d0ac6014820309ed015e18882b080ab015c000805485670c34159415782f20292007c00f019100e60ab80388a0b010404342a3858a0a8a15fc307057d0b7e18882de810b01040424187830e0964109422b8046081c097822b0359140e00e805285770c1c15d450185fa0b9227fc4e504790bd601482f489fb018c01280d900d50bf617782fc85b30b640dd4295861a0a5227dc1dd01fa030a229c26f00d90b2618882c8889f0adc14c42f580d606ac137c2a3058a0b42133c0bb00b50976133826e8323099c12e819104dd0ad6070844e850b035c06784528507042409f424b859a083e18382b482ff05ac0bf41ff850a092c141412984d604a40ff8212841b0834126820e84bf097c105422b859e08ac147c28f05e900e601c807485970be407fc30d0595031609581f9042502b6024801900e6021c04280ad018a069407f44f98406008c0d644f780da0a3614e828d059606b227ac203047513ce14f84f1860e0b8a277c2cf05830bbc160406d80c601b2040c065010113b60a9807489d7058c04344e9826a0172273c299054b0c3c15242b7861e0ada272c2fd05de0a82093c1270425) (ReplayFast.packedGroup 6 0x10c220842900fa0384146820100a60ab41ba40538086110421480e1051a0804092829d052a01f401d814500520cac084811f025a014c02a80050162027c2238119018905ae09a82ee80fb156c03e828c814f04d40534165808e06ca0aac3830a260eca09bc27d03d904760d282ac821b070c0f240c5861e107a055c10d0156096a048c0f70185020607083b280fb038422040178052005c09685548087010c1584059829e0202021c14500fa010c02c8091026a00d41568109023609840c0805e812301f40218059028a020609a803501020ab4084811b026e0984105825104aa07ec0cd813f011e05842ab408d81b201ba021c043056102060b5816f0235010e0a2807d00b204d40aa804280b308341018320808704d401a82ad0212016c0bb811b02d605f4105825104ae07ec02c804300320314048407d8562023403e8081023a148a0a0c0eb072902360a082b08103050403e80810206148a040c1410052080c0d682d10546023403e812506920d1c040414180fa05341ca814106f6080c01481ad059e0bf41cb8235073d050603e808d06860d14040411d81c203641bf410381be03841d440d382a2069a046c52300fa142c1c980e1074501f6183807c8103042402d81550262042401d815502660634025808c80fb09a4168806105460b1c15280290a460ac40658145029a047403e80810a9a13f406780d3007e14942818103025a0b6c0e2823d015d034e21b814103e21012040c07d040609a416382d10546018429182b1028a053408e82cf05fa018c04080d30506127411783af038a0a240f1849681a709a41688061007e140c09682b1028a148c06580a703e2034a040c42503e2105c06b842680fb09a416382d10546018429182b1028a053408e80cb054a00a40af80810a9a13f4067807d086e10340a0c0a7025a0154058832f083502060af820304d20b1c16882a300c2148c1588145029a047406582a5059e0bf40a081650102071422c8513094905962038513084d05060af8141007e020428181c5025a029c24e4141884a029c0bd81650856068413b83ae823b142c152825f028215342858029023a149408182db038a12fa0a0c0cb091a0bb40ca8141027a06f4136425f8a1600a40af825f023a01f601f8525020601f208ec50b0239097e0af84230102071424a41cb813e0ca2050c12d023d005e01482d502f6072c1008017035a028416880b100c2149211ec0e1021200a401d81cb023e08040d682c705a20a94030852502060b6c0e284cc823b0384217410b82b60bca053c03b02f60b540e580170216097c053409781b202d427e828d053a080414a82b300aa047404b41a7831e06f40a0419d84f6069c0ce41a9838206a2107c279047906ee166820f013906a613c823100c6076417481bb05ee06a41d742ad826a0ab211ac27901ce08d21d7c2310471079601f81e4846b08d411c433f83b20eaa072c23104f6039419f42d582b60b52126c0eb049907a613c81e8865f05ec197411d825a05cc08e4359846213d20f5c1cd03b207aa05ec03b01790c3e067844f019e1452173c35905ce0c3a1adc50104810d660ed81cd01aa079a046c08d00310d5e11882e885a7008c05a84fb039a037429d424b89f6092c169435582f20a4a1a9c0d10a2908f6118823c8243029c00b812082f30b24054407980ce077428e8078805f00bc287407181e201c2064c0ed019105560848155039504de01a813702f10b4e0688023016a022c28842c385ee0b4c122423f85860bfa0f8c109032a055409e417982f2046a0acc2fd047d01e607c81dd03e1003e0ac819501de13fc0078078856b037415a432f811e03b405042b5839a13e2083c1a7020d034e06982b501b2039c23e42b581a60ad4228432b807a146c006430d893a03ac252413b827613ea17ac0e109f10bce0bd8509023a02c40968054812f02d42908005012d0bb624780d708f50b5e04780ed007605ec053419b8286066c09f42d582f60472138c02f061909360a6824c846f034411b411980760462137c06705e5058e0e181628493052c1954235837208d2121c02d05e903160aa80c48453090c0f941f780660b5a0e8c033011e04a400c41cb807608a20c9c0290a3e0cba059c0b5012d021606e854080b705440c981610279010605983f1093e010409284ce80a300d402384e880830a6424f8041087a13540e18139099d010605983f1005201441d7835b06ae0104042850500b600d401984b908d2081c0e5829d01fe0bd426741cb81660fc424f8051075e01041ab835b010a141402d803309fa11a20e4c03509d104ee1378300816701442a183ae80a3014424f40ad807e14a2028c4d900a20fc40db852301c2133a028c35506b2133c26a81d9015a10f401f81c301f614a415582ed03e606dc0ec81c300ca00fc29482a7051609c41548295059201fc01181ab035a01440e581c903ee02cc12482d503a102b61a98469006e01d410e813b01590d4e0db8023099e13540e680dd0a7d0d4601f81b70a410cee0668538865b070c09c4095812a0152186c4ef035901fe07d81c303b201fa178c54905a10ba60ec852e8577023c063429b85760ba2133c01d007e0a6c02941a584020a3202dc1a500b5091e019826683df091c18281ee80ff01fc0f84177806a05dc09b811a831f03b4196417f831e)) (q (ReplayFast.packedGroup 6 0x63c069809501da06540de81df02c2029c15d8143031602aa0bec20900d9044617181ae80cf019c153854a8007037411882790a7a0b9417082fd0566083c11c8111000505561be8155071505d6079839a82b3140403640e982920734074815880fb05d403e417b80b610da05fc209017d041e10480fc81b7036c08340d183b6034407e415984fe08242a38177059e06e40ac41778672151a0b9c207032502fe05f824282e30b7417a416f840a10ba0b6c1c50a6104c6098825304ea06fa06fc0df0619028e01d80a2827f019409f4169840e03f20aec0dd01f9030e05a803f018503f612182e301f9054e01182f10359037e07080df099904de21784eb07450206011808108c901f60a9807c821b02d408640e381c604da033c06704c503f60e681e6813b0084040409b81fa070c06b852680070274001809a81cb03840ae4025804a0392059c01f016503960a680e482bb03ec2934081825e06dc0404133826613f2089c023022503260ec80c882b7056c021803708ba12cc0e6801f02ba059e065850c82bb07640db833682b7150c1d0413b84f20d6c09d40f384620922016c17300590296052847b08fe120411880f307be150c1c4807584d608ac0a282110aa601d2079c47f090208c4052824908f5029623f803907be014404683888147028c052817b01e504fe11881c505b100be143802e827b060c127825d030e096409e820b027d04f60b7816d02ce05a409e402d805a090c0e681ba80bb04d402e415581fa0b9a02ec035001a017209fc215027e085c1128221066904fe09f821b043e0cca09fc331044e0d0209dc2790aa101fe01f807e82730abc056410d81f60432099c4e70a5104c613982528033082400c4037806e13b2092c203040e124a090c1c7036e0a1208ec1cf01d7070c07080ea822f033c13282990abd04560db82d28173018c0ec81c3046500660a58018808b017c02e80450171042e03580d70ac102061aa85548093020426584d700821574024821d0086073c108815f0382076414381ee81f306dc0094081808610e404083ad007e135c24d822d0081020621c81c301f20fbc04080470366132c0e780eb093503e621c8543075a008c01c84b7008604bc0db8163093503ae09c807f0532153a064c1c300ca0a22000c1c504de0a641488001000608da021c4d1019212d401c83ed008601440db83aa81931264264804103fe09e406483ed0a8613b41d5803708ce073405a832303ae0c52064c4c900821264070814b004e01bc15082fd041e134a063c1cd01ce13cc18040198052006403740c580520c440d740c381ba041205ec1f5060a091204ac1e1012902ee07481ea80d7035c0354049809206d2025c02b009502de0c2818902da05c4053c101018d028619f83a8813f00a4037809785420bf41ac4095811e065c064408d836e010a019c0370065006600c829c805f03e419d81dd005d016606d8175029209ec02c407d863605fc189407183b603440f4406d84f20eba02cc19d047e090202ac0250119012e0ba811680670574038402f85720bac0f9401981fe06ba00bc151027d004e0098017008601a40408317023203d200bc0190026005c021802900da0a7414a80ff035a00cc0aa85550432088c021802900da0a7407f802f00aa0a84147804a80ab118c09d84bc8097053c0c8831e806700a4036829d01fe06b41008453038e010c019805500b2012c1c84053865a0ee2025c08f017a0d2c1a6803b0212047c0a780f700a602dc051804b013d0166021808100d20304079831680ab00ec014806d053a03fc0d68201052a02842aa4033805201b414e80ff005e0a64152804300a900660148017003201b414e80ff00fa06b200cc043002e110409d84110086004c21c842901be0a342ad803b0402005c014806d053a0a541ba8109029e0cac0e54013802e004c0ad831c8027005c014801909ee010c2498453038e12f409d80e108c600cc05d8247063a0c5c009819f0149006600b8043005200640368299053a0a9407f802f00ab0e9406284928033005c021802906ea10cc2ad812f0a0e09c200bc0170086006402c828d0402081c04a8513055a015204ac2ad08c501f610082ad0ab5006600b8043003201f40aa802900d60a641528043007e025428981570945025601f84570a5211c203ec01700b3010c02c851301b2128a02cc45701c211b200cc019002e0514021802908220dd404b842880a704cc098818c8033005c021801900b20e9402981a280b304ac01f846302ae124a029c38301b20e6a00cc02908220dd4219855b025e00bc28c828d059e0b4400382c100c2025408a401780fa005c08e81450196029c02c401780fa00ec02980430052005c0358299054a0adc075839b076604241de81c501860e44047810b007a0062085c529077103de0b08198818703dc16280c281d70a341008176802f0514029807d002e010c040c12501be03ac2514017808600a400b828d00d60a141008299053a071c14a82d702160e4413283b8802f05ec01d80430052032c040801705260b240d681ab0402071c090408181020e6a0bbc0a104cd049624d80e10995031601f80c480fb010c029807d0233011c123407d80fa04ac103839b01020a3203ec029074a124c01f807d00d60a6415280c58a52130a03ec0e10979015610384bc80a7) (ReplayFast.packedGroup 6 0xc41f0800700020d7c00f803f016a043405682a9052a087c0274031802e001c00083f70462070c122828707f100ae0038001060600a616481508047005c003800107ee08c40e183e107f203ec143828102ca08440e780bc803b001c00083d50072117c00e809d06fd007600380010a860f5200dc0070949005e00384db002e00dc00384a308da03ec00d83b3015a0a9c15582b9057e137c19d80db090e003c024401b8a86005e00083f5000f008c01b8039003a001c2318007003a008c02585350a8600e41d24007806208c400e8023007200dc0258065000e118409c82e900360b74091815a800f001c02580c3003a008c01c8031038a019400d801702b5006e00e8023007200dc109800f02a9001e101802300720074014815b009613b400d81cd000e131a014c01d004600e4018804b001e00a4241401d807600740118037009611c401581cd040e06bc168806106a2150c1dc403b803a008c01b80310096081401d847504f200f42a183808077037406881cd01d20134021800f09150076025801d015a05e4153401d809603ec011803700620714032803b0a8607641c1823105160bac00e83868077019c02580dd03b200ec08383be80cf012c07d8031038a007417582df0569014e05a8098809b056429e4031804600e401b804d00ce0e14239847708ca00c40398209028a014a033c0230a86012c06e8023007201341dd8169074d016e102805880a7032c09d8478809b012c29a8023007200dc040404b804600e401b805b0096014c0118039006e08c4092804c80b7008c01c803700b6012c02984b102620a1c092820d036e0cf202dc03b0735013606482f7058e01b40264053892212a42568455046209e405f404d8486116a025c023009600e424a404b807602741ce403b8a86008e00080230076080c025804d07d2029c1f1404d8002008c01d82030096046402683d7014e0f72026c03b0002080c05b404b87ce046405b83da807700041fd80010802071401183e501f6100c00e82eb05be046415a83d88047008c0258231007600040328269007a0b1c13c82e907fd012e01d8001004609a416382a507ce02b41fe403d807a0b2c134403b80460004101836506c2029c1b3402380020d8c00083fb000202741f581b707ca0c241ec803b004601fc0b181cf025a01340d881f9023d005e0ec8231002d00f610183ae8053076c11881c500ce04fc00282bd0121005e29980ba800f044407140018002001c00b802902320594239811d08b100a600b8007023211ba00bc007002e0464028846d01e6117a00bc0170232001c028803d08e1005e00b8007005204640288457024a029a014c11908b5005e0148016807b03cc230400181da000200ec1d909c9000600083b9000200a400e803d002e0eca01ec39b000300a400e800700020e041bd801706fd000600e8231005201ec01e8399076200041c78011049a010a01ec01d007a08c40e2802900ca01ec1cb830b02160a8c052829f0022050201ec02900f6045c00b838d0022040c1d4814d013d007601e801d009613740e1807b094a03ec08b829b00b61222025c00708dd007601e801d007e001c02580af08e6039422c404b807a007401f804b00a6070c07280a5007a014c01f81c3003a0394257852d00f60a7c02dc01101bd014e02980e10955014e27180d30079012e01e80d7024200f400e803f0136012c28c84c48097007401f809b00d60a7414a8299056e01a425580c10122022405180b10a6d00f61dd839d076a00a4148832d0531005e148811b0531001e05c8097000e13f414c8053002e0ed419683ba802f012c01e81b303a6025c27e8299054a0a8c05c80d9000e024c034807b027e03cc00b83b102ae0e8c07d8083029e04240af80f703e2040405080f5029a0c9a00bc09701b2005a025c09709fa0a6415280b901b2001c0a181330772005e0e680aa800f049c07580510502001c25f80c504aa07e425e82530982080c1438324800f025c27e82a10582049c099800701f603ac094816503a6014403d80170096081c266820d0632016c0804017812e049c27e8299054a020c0af8133000e04a414080c503fa13f415082c101e6012c00b412781d6014426e84bb01e6136a075c09702ca073c07580510326080c0b984c2818b01340628281024e075402f4017802e0122062c0970172031405c809709fa0a64029c0530765031627e8299054a0364118809f040609240a6819307460ea40ab83b103e2057c041404d809a06ca05cc0c5012f02e404b807b025602341cc412b81f20e6a05cc09700f6004c0db839701720e6a04bc09700a2123c24880b90925025e0958097095612bc05c84a4812f05d4140821102c212a4250814b012d05860e2816101ce05a60ec816882c3128c253823102960d6414382c2828f06a40094097812e0c02053c231014d046e14b82a5038a046a025c147040e012a08dc1d901f603241148082805b0804016811a827301940e181390615055e1cb83b1022e0e320a8c26907e9029e06480a682870ec4294839681db01ec07c40d3836e148a062c03f036e055a053c2f7014d02de06e81cd0486057416681d909e214f41ff40ab84060312053c2790471025600783a8811f140429e407185f613c40384047808e0742008c151032a063c07681bd016e050c0088151011e))) (q (q (ReplayFast.packedGroup 5 0xdc01280110a8602240e6800900d9002e0128011006200e4037803700160182018c0390a8600c4008800f014e056a005c00101a1002627c82dd05c20adc00482b30a2a01d40058088806300e40324025804a00dc0414025804a00e400f402580220094074800f007d009600880a503b600dc01c8083003e03540e6817704f2016a008c039003a00c400340058096027c02c8095009e001402b803d04f20152002c005012a021405080590382013c1188165008e073c03c807c800b00140db8056800b014401280ab00ae025402780a9058e0adc103812f036e027c169811302a602840a4800500d6004403e83530095002600483568157009408c82070142013c04f80b70129023e047820e814f09fc01e40a3836e092a000c0010ab5028600083c0813f00041e2409d80020dd204dc00106ed02660008440812f0004214409580020f2a049c00108290246000841081170004207408980021012041c001080d0206000840a80ff000421d407d80020f0a03dc001084101d6000836a80df000420c406d80021072035c001079101a6000837080cf00041b7406580020db2030c0010811016e000842c80b300041e8405780020d7202ac00107a5014e0008412809f00041e7404b80020f32024c00108910116000842a80870004221403f8002109201dc00106e500ce000843e805f0004223402b8002112a014c0010899009e0008368804b00041e34023800210d2010c0010865007e0008422803b0004217401b80020de200bc0010861002e00f8052800f000400384eb0882000400384eb088a0d3c09e8231001600e40b581c9026a00d41e5840d002a0114012817a801700042758445084e04dc00583cb006e084c206843702de0162005c001004e052c213820904760be417f80ff054606bc0378055038e032c067840d03ee106a003c001060e0dc2000c01b000e137400580070002006c1f9400b8036001c00585430761002e005801b00860074005801b002e001c01c8037097611ac0a480b500f9002e005801d8036001c250400b8426003c00d8007090a002c01c801b000e12ea005c01b000e0ec40b682a705520a540198021007e019400e80b5009e015c010808b019a002c08780b28037006c011800700020f840568029054d008e011801b806e006a011c01b000e000408c835e803700bc011802b0072001c247801b002e00c61188074805f008c2a1802b000e0e5a015c023003a00ac01f80b502ce0412015c01d004600ac01c8017000e12fc27083b50426016c266402b8a86008c01c801d0386005c00383b7074600bc102838d00b20252011c023003a001c000835f0056) (ReplayFast.packedGroup 3 0x3c01b8090801f002c0018097022a004a005c015000a004c0078043003601fc07880ef00a6002c022401b805200dc01c805301d2008a007c043002a00140148037007201dc007401580260234014401380260c1c04e4013860e00ec00a8005003601a400981a901350056043809d0006026a007c053004603a403f400d800600ba005c0a300f5002600a802d0019000e01b800b004a00442a182090006009c07480d100ce003c03a4003801600940088009001e00c405a81cd01d2000c02040318012003c01b8011014e0202004c031006e0094008808901ba0022018c011004a002c104803701a2024c038817c8013)) (q (ReplayFast.packedGroup 2 0x25c000815c8027002c0ec80730072032c00080fc800700340298013000a000c04840138126014c0a38090801b00cc0458049001a0014073800b039a00ac0178019009a023c00b8201028a0172008c04300220262007c063003a008c010801f06ae05c2003c0070085002e005801301f20012005c00b0006) (q (ReplayFast.packedGroup 1 0xc00581190002000e008800501f2001a000c00d0006004c00280e7001607640008035026a072402f80b100120514063400181ce07340ec800f0032) (ReplayFast.packedGroup 0 0x60e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10925 : (runProg 5 (evenMask 217) (s10925,get4 s10925 0) p10925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h52 h72 h85 h88 h98 h99 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u108 (R u104 (R u99 Z1849 99) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u112 := (R u104 (R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103) 104)
  have u120 := (R u104 (R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103) 104)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u104 Z2466 104) 108) 112)
  have u110 := (R u112 (R u108 (R u104 Z2472 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2478 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2479 104) 108) 112)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s10925 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2541,(R (R Z7034 u118 118) u119 119),(R u1 Z3 1)⟩,⟨(R Z323 u8 8),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R Z7305 u80 80) u119 119),(R Z323 u8 8)⟩,⟨(R (R Z775 u80 80) u111 111),Z3818,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1356,(R Z6759 u111 111),Z1356,Z1356⟩⟩,⟨⟨(R u1 Z38 1),(R u52 Z2661 52),(R Z7066 u119 119),(R u1 Z38 1)⟩,⟨Z506,Z3378,(R (R (R Z7474 u80 80) u110 110) u111 111),Z506⟩,⟨Z934,(R (R (R Z4862 u8 8) u72 72) u100 100),Z934,Z934⟩,⟨Z1552,Z6795,Z1552,Z1552⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z2779 u38 38) u56 56),(R (R Z7160 u110 110) u118 118),(R u65 Z115 65)⟩,⟨Z618,Z3495,(R (R Z7556 u110 110) u128 128),Z618⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5854,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6884,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R u121 Z2981 121),(R Z7210 u111 111),(R (R Z193 u72 72) u100 100)⟩,⟨Z686,Z3745,(R (R (R Z7842 u110 110) u119 119) u128 128),Z686⟩,⟨(R u88 (R u85 Z1176 85) 88),(R Z6726 u111 111),(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u101 Z2322 101),(R (R Z6940 u80 80) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u34 Z2560 34),Z7039,(R u1 Z12 1)⟩,⟨Z406,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z7386 u110 110) u119 119),Z406⟩,⟨(R u85 (R u65 Z862 65) 85),Z3824,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1385 91),(R Z6764 u80 80),(R u91 Z1385 91),(R u91 Z1385 91)⟩⟩,⟨⟨(R u34 (R u1 Z42 1) 34),(R (R u52 Z2668 52) u56 56),(R (R Z7079 u80 80) u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z541 91),Z3385,(R (R (R Z7480 u80 80) u111 111) u118 118),(R u91 Z541 91)⟩,⟨(R u91 Z977 91),(R Z5092 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u34 Z1726 34),(R Z6833 u110 110),(R u34 Z1726 34),(R u34 Z1726 34)⟩⟩,⟨⟨(R u99 (R u65 Z127 65) 99),(R u57 Z2929 57),(R (R Z7165 u111 111) u119 119),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z669 u69 69),Z3633,(R (R Z7718 u110 110) u111 111),(R Z669 u69 69)⟩,⟨Z1113,(R Z6008 u110 110),Z1113,Z1113⟩,⟨(R u34 Z2122 34),Z6890,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨Z247,(R u121 (R u91 Z3038 91) 121),(R Z7247 u128 128),Z247⟩,⟨Z690,Z3750,Z690,Z690⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6731,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6945 u80 80) u128 128),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2594,(R Z7050 u118 118),(R u65 Z22 65)⟩,⟨Z455,Z3351,(R (R Z7406 u80 80) u111 111),Z455⟩,⟨Z901,Z3868,Z901,Z901⟩,⟨(R u91 Z1424 91),(R Z6776 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z62 65),(R u37 Z2703 37),(R Z7090 u111 111),(R u65 Z62 65)⟩,⟨Z565,Z3413,(R (R (R Z7487 u80 80) u118 118) u128 128),Z565⟩,⟨(R u88 Z1016 88),Z5403,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R Z6869 u110 110) u111 111),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103)⟩⟩,⟨⟨(R Z163 u8 8),(R u121 Z2936 121),(R Z7182 u110 110),(R Z163 u8 8)⟩,⟨Z675,Z3641,(R (R Z7724 u111 111) u118 118),Z675⟩,⟨(R u88 (R u85 Z1123 85) 88),(R Z6226 u119 119),(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R (R Z2194 u35 35) u44 44),(R Z6899 u119 119),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u57 Z3116 57),(R (R Z7284 u111 111) u118 118),(R (R Z294 u69 69) u72 72)⟩,⟨Z714,Z3757,Z714,Z714⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6742 u110 110),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2404 u48 48),(R Z6991 u128 128),(R Z2404 u48 48),(R Z2404 u48 48)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u52 Z2651 52),Z7054,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z481,Z3372,(R (R Z7439 u80 80) u111 111),Z481⟩,⟨Z911,(R (R Z4778 u8 8) u72 72),Z911,Z911⟩,⟨(R u85 Z1487 85),(R (R Z6788 u80 80) u111 111),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z2774 u38 38) u56 56),(R Z7125 u118 118),(R u65 Z67 65)⟩,⟨(R u108 Z600 108),Z3443,(R Z7521 u128 128),(R u108 Z600 108)⟩,⟨(R u88 Z1032 88),(R Z5776 u100 100),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1885 37),(R (R Z6875 u111 111) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R Z188 u72 72),(R u121 Z2943 121),(R (R Z7200 u80 80) u119 119),(R Z188 u72 72)⟩,⟨Z682,Z3670,(R (R Z7731 u118 118) u128 128),Z682⟩,⟨(R u85 Z1129 85),(R Z6531 u128 128),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z2278 37),(R Z6914 u118 118),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3172,(R (R Z7292 u119 119) u128 128),(R (R Z298 u69 69) u102 102)⟩,⟨Z728,Z3813,Z728,Z728⟩,⟨Z1347,(R Z6747 u128 128),Z1347,Z1347⟩,⟨(R u121 Z2516 121),(R (R Z7026 u110 110) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u52 (R u34 Z2553 34) 52),(R (R Z7035 u118 118) u128 128),(R u1 Z5 1)⟩,⟨(R Z324 u8 8),(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7315 u111 111),(R Z324 u8 8)⟩,⟨Z778,Z3820,Z778,Z778⟩,⟨(R u91 Z1378 91),(R Z6761 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩⟩,⟨⟨(R u34 (R u1 Z39 1) 34),(R u52 Z2662 52),(R Z7068 u80 80),(R u34 (R u1 Z39 1) 34)⟩,⟨Z507,Z3380,(R (R (R Z7476 u80 80) u110 110) u118 118),Z507⟩,⟨Z935,(R (R Z4874 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1590 91),(R Z6800 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u65 Z116 65),Z2821,(R (R Z7161 u110 110) u119 119),(R u65 Z116 65)⟩,⟨Z640,Z3604,(R (R Z7558 u111 111) u118 118),Z640⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5970 u80 80),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6885,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u121 Z2982 121),(R Z7212 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨Z687,Z3746,(R (R (R Z7846 u111 111) u118 118) u119 119),Z687⟩,⟨(R u88 (R u85 Z1177 85) 88),(R Z6728 u118 118),(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨Z2339,(R (R Z6941 u80 80) u111 111),Z2339,Z2339⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R (R Z2588 u98 98) u116 116) u118 118),Z7042,(R (R u1 Z18 1) u33 33)⟩,⟨(R u1 Z411 1),Z3319,(R (R Z7391 u111 111) u128 128),(R u1 Z411 1)⟩,⟨(R u65 Z866 65),Z3840,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1392 91),Z6765,(R u91 Z1392 91),(R u91 Z1392 91)⟩⟩,⟨⟨(R u1 Z43 1),(R (R u52 Z2670 52) u56 56),(R (R Z7080 u80 80) u119 119),(R u1 Z43 1)⟩,⟨(R u91 Z544 91),Z3386,(R (R (R Z7481 u80 80) u111 111) u119 119),(R u91 Z544 91)⟩,⟨(R u91 Z980 91),(R Z5376 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z6834 u111 111),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩⟩,⟨⟨(R u99 (R u65 Z129 65) 99),(R u121 Z2931 121),(R (R Z7166 u111 111) u128 128),(R u99 (R u65 Z129 65) 99)⟩,⟨Z671,Z3635,(R (R Z7720 u110 110) u118 118),Z671⟩,⟨Z1114,(R Z6018 u118 118),Z1114,Z1114⟩,⟨(R u34 Z2134 34),(R Z6895 u110 110),(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u121 (R u91 Z3040 91) 121),(R (R Z7278 u110 110) u111 111),(R (R Z269 u8 8) u38 38)⟩,⟨Z691,Z3752,Z691,Z691⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6732,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),(R Z6956 u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2642 u116 116) u119 119),(R Z7051 u119 119),(R u65 Z25 65)⟩,⟨Z459,Z3352,(R (R Z7408 u80 80) u118 118),Z459⟩,⟨Z906,(R (R Z4736 u8 8) u72 72),Z906,Z906⟩,⟨(R u85 Z1475 85),(R Z6779 u80 80),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z63 65),Z2758,(R Z7092 u118 118),(R u65 Z63 65)⟩,⟨Z570,Z3415,(R Z7516 u110 110),Z570⟩,⟨(R u88 Z1026 88),Z5405,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R Z6871 u110 110) u118 118),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103)⟩⟩,⟨⟨(R Z164 u8 8),(R u121 Z2938 121),(R (R Z7196 u80 80) u110 110),(R Z164 u8 8)⟩,⟨Z676,Z3661,(R (R Z7725 u111 111) u119 119),Z676⟩,⟨(R u88 (R u85 Z1124 85) 88),(R Z6228 u119 119),(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R u108 (R u99 Z2205 99) 108),(R Z6900 u128 128),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R u121 Z3142 121),(R (R Z7285 u111 111) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z721 u80 80) u110 110),Z3763,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1307,(R Z6743 u111 111),Z1307,Z1307⟩,⟨(R Z2406 u48 48),(R (R Z7022 u110 110) u111 111),(R Z2406 u48 48),(R Z2406 u48 48)⟩⟩⟩,⟨⟨⟨Z35,(R u52 Z2655 52),(R Z7062 u110 110),Z35⟩,⟨Z482,Z3373,(R (R Z7441 u80 80) u118 118),Z482⟩,⟨Z930,(R (R Z4800 u8 8) u72 72),Z930,Z930⟩,⟨Z1496,(R (R Z6790 u80 80) u118 118),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z2776 u38 38) u56 56),(R Z7126 u119 119),(R u65 Z69 65)⟩,⟨(R u108 Z606 108),Z3446,(R (R Z7552 u110 110) u111 111),(R u108 Z606 108)⟩,⟨(R u85 Z1069 85),(R Z5777 u100 100),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6876 u111 111) u119 119),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R u121 Z2945 121),(R (R Z7201 u80 80) u128 128),(R (R Z189 u72 72) u100 100)⟩,⟨Z683,Z3722,(R (R (R Z7834 u110 110) u111 111) u118 118),Z683⟩,⟨(R u88 Z1132 88),(R Z6532 u128 128),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z2285 37),(R Z6915 u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z300,Z3173,(R Z7293 u80 80),Z300⟩,⟨Z733,Z3814,Z733,Z733⟩,⟨Z1350,(R Z6749 u80 80),Z1350,Z1350⟩,⟨(R u121 Z2519 121),(R (R Z7028 u111 111) u118 118),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z2554 52),Z7037,(R u1 Z9 1)⟩,⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R Z7383 u110 110) u111 111),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z799 u8 8) u48 48),Z3822,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1383 91),(R Z6762 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩⟩,⟨⟨(R u1 Z40 1),(R u52 Z2663 52),(R Z7071 u80 80),(R u1 Z40 1)⟩,⟨Z509,Z3382,(R (R (R Z7477 u80 80) u110 110) u119 119),Z509⟩,⟨(R u91 Z967 91),(R (R Z4893 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),(R Z6803 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨(R u65 Z117 65),(R Z2827 u56 56),(R (R Z7162 u110 110) u128 128),(R u65 Z117 65)⟩,⟨Z645,Z3613,(R (R Z7559 u111 111) u119 119),Z645⟩,⟨Z1095,(R Z5972 u80 80),Z1095,Z1095⟩,⟨(R u37 Z1974 37),(R Z6886 u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u57 (R u27 Z3015 27) 57),(R Z7213 u119 119),(R u37 (R u1 Z207 1) 37)⟩,⟨Z688,Z3747,Z688,Z688⟩,⟨(R u88 Z1232 88),(R Z6729 u119 119),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6943 u80 80) u118 118),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z2590 u98 98) u116 116) u118 118),(R Z7047 u110 110),(R u65 Z19 65)⟩,⟨(R u65 Z434 65),Z3322,(R Z7400 u80 80),(R u65 Z434 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3854,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1393 91),(R Z6773 u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),(R (R u52 Z2672 52) u56 56),(R (R Z7081 u80 80) u128 128),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z550 91),Z3388,(R (R (R Z7482 u80 80) u111 111) u128 128),(R u91 Z550 91)⟩,⟨Z989,(R Z5377 u100 100),Z989,Z989⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z6836 u118 118),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩⟩,⟨⟨(R u99 (R u65 Z130 65) 99),(R u121 Z2932 121),(R (R Z7170 u118 118) u119 119),(R u99 (R u65 Z130 65) 99)⟩,⟨Z672,Z3637,(R (R Z7721 u110 110) u119 119),Z672⟩,⟨Z1115,(R Z6020 u118 118),Z1115,Z1115⟩,⟨(R u34 Z2135 34),(R Z6896 u111 111),(R u34 Z2135 34),(R u34 Z2135 34)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3052,(R (R Z7280 u110 110) u118 118),(R (R Z270 u8 8) u38 38)⟩,⟨Z703,Z3754,Z703,Z703⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6734,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2355 u38 38) u48 48),(R Z6987 u111 111),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u52 Z2649 52),(R Z7052 u128 128),(R u65 Z26 65)⟩,⟨Z471,Z3353,(R (R Z7409 u80 80) u119 119),Z471⟩,⟨Z907,(R (R Z4749 u8 8) u72 72),Z907,Z907⟩,⟨(R u85 Z1481 85),(R Z6782 u80 80),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z64 65),Z2760,(R Z7093 u119 119),(R u65 Z64 65)⟩,⟨Z576,Z3417,(R Z7517 u111 111),Z576⟩,⟨(R u88 Z1027 88),Z5409,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R Z6872 u110 110) u119 119),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u97 97) 99) u100 100) u103 103)⟩⟩,⟨⟨(R Z166 u8 8),(R u121 Z2939 121),(R (R Z7197 u80 80) u111 111),(R Z166 u8 8)⟩,⟨Z678,Z3663,(R (R Z7726 u111 111) u128 128),Z678⟩,⟨(R u85 Z1126 85),(R Z6529 u128 128),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R Z6911 u110 110),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R u121 Z3143 121),(R (R Z7286 u111 111) u128 128),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z723 u80 80) u110 110),Z3799,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1324,(R Z6745 u118 118),Z1324,Z1324⟩,⟨(R Z2407 u48 48),(R (R Z7024 u110 110) u118 118),(R Z2407 u48 48),(R Z2407 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u52 Z2656 52),(R Z7063 u111 111),(R u1 Z36 1)⟩,⟨Z485,Z3375,(R (R Z7442 u80 80) u119 119),Z485⟩,⟨Z931,(R (R (R Z4803 u8 8) u72 72) u100 100),Z931,Z931⟩,⟨Z1526,(R (R Z6791 u80 80) u119 119),Z1526,Z1526⟩⟩,⟨⟨Z88,(R (R Z2777 u38 38) u56 56),(R Z7127 u128 128),Z88⟩,⟨(R u108 Z607 108),Z3449,(R (R Z7554 u110 110) u118 118),(R u108 Z607 108)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5778 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1901 101),(R (R Z6881 u118 118) u119 119),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R u121 Z2976 121),Z7204,(R (R Z190 u72 72) u100 100)⟩,⟨Z684,Z3742,(R (R (R Z7835 u110 110) u111 111) u119 119),Z684⟩,⟨(R u88 Z1135 88),Z6713,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z2291 37),(R Z6916 u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3174,(R (R Z7301 u80 80) u110 110),(R Z321 u8 8)⟩,⟨Z739,Z3816,Z739,Z739⟩,⟨Z1351,Z6750,Z1351,Z1351⟩,⟨(R u121 Z2525 121),(R (R Z7029 u111 111) u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u52 (R u34 Z2557 34) 52),(R Z7038 u80 80),(R u1 Z10 1)⟩,⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3219,(R (R Z7385 u110 110) u118 118),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z801 u8 8) u48 48),Z3823,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1384 91),(R Z6763 u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u1 Z41 1),(R u52 Z2667 52),(R (R Z7076 u80 80) u110 110),(R u1 Z41 1)⟩,⟨Z510,Z3384,(R (R (R Z7478 u80 80) u110 110) u128 128),Z510⟩,⟨(R u91 Z971 91),Z5058,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1622,(R Z6804 u119 119),Z1622,Z1622⟩⟩,⟨⟨(R u99 (R u65 Z118 65) 99),(R Z2831 u56 56),(R (R Z7164 u111 111) u118 118),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z665 u69 69),Z3632,(R (R Z7560 u111 111) u128 128),(R Z665 u69 69)⟩,⟨Z1112,(R Z6006 u110 110),Z1112,Z1112⟩,⟨Z2117,Z6887,Z2117,Z2117⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u121 (R u91 Z3029 91) 121),(R Z7243 u111 111),(R u37 (R u1 Z212 1) 37)⟩,⟨Z689,Z3749,Z689,Z689⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z6730 u128 128),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6944 u80 80) u119 119),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z7048 u111 111),(R u65 Z21 65)⟩,⟨(R u65 Z437 65),Z3326,(R (R Z7405 u80 80) u110 110),(R u65 Z437 65)⟩,⟨Z885,Z3866,Z885,Z885⟩,⟨(R u91 Z1423 91),(R Z6774 u111 111),(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),Z2700,(R Z7089 u110 110),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z557 91),Z3390,(R (R (R Z7486 u80 80) u118 118) u119 119),(R u91 Z557 91)⟩,⟨(R u52 Z1005 52),(R Z5379 u100 100),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6838 u128 128),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩⟩,⟨⟨(R Z162 u8 8),(R u121 Z2934 121),(R Z7173 u80 80),(R Z162 u8 8)⟩,⟨Z673,Z3639,(R (R Z7722 u110 110) u128 128),Z673⟩,⟨(R u88 (R u85 Z1122 85) 88),(R Z6148 u110 110),(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨Z2170,(R Z6898 u118 118),Z2170,Z2170⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3100 u116 116) u128 128),(R (R Z7281 u110 110) u119 119),(R Z272 u38 38)⟩,⟨Z705,Z3756,Z705,Z705⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2403 u48 48),(R Z6989 u118 118),(R Z2403 u48 48),(R Z2403 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u52 Z2650 52),(R Z7053 u80 80),(R u65 Z31 65)⟩,⟨Z480,Z3359,(R (R Z7438 u80 80) u110 110),Z480⟩,⟨Z908,(R (R (R Z4758 u8 8) u72 72) u100 100),Z908,Z908⟩,⟨Z1483,(R (R Z6787 u80 80) u110 110),Z1483,Z1483⟩⟩,⟨⟨(R u65 Z66 65),Z2762,(R Z7122 u110 110),(R u65 Z66 65)⟩,⟨(R u108 Z595 108),Z3441,(R Z7519 u118 118),(R u108 Z595 108)⟩,⟨Z1029,(R Z5774 u100 100),Z1029,Z1029⟩,⟨(R u52 (R u34 Z1834 34) 52),(R (R Z6873 u110 110) u128 128),(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩⟩,⟨⟨(R Z167 u8 8),(R u121 Z2942 121),(R (R Z7199 u80 80) u118 118),(R Z167 u8 8)⟩,⟨Z680,Z3666,(R (R Z7730 u118 118) u119 119),Z680⟩,⟨(R u85 Z1127 85),(R Z6530 u128 128),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R Z6912 u111 111),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3158,(R (R Z7290 u118 118) u119 119),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z726,Z3810,Z726,Z726⟩,⟨Z1344,(R Z6746 u119 119),Z1344,Z1344⟩,⟨(R u57 Z2493 57),(R (R Z7025 u110 110) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u52 Z2657 52),(R Z7065 u118 118),(R u1 Z37 1)⟩,⟨Z491,Z3376,(R (R Z7443 u80 80) u128 128),Z491⟩,⟨Z932,(R (R Z4810 u8 8) u72 72),Z932,Z932⟩,⟨Z1543,(R (R Z6792 u80 80) u128 128),Z1543,Z1543⟩⟩,⟨⟨(R u1 Z89 1),(R Z2778 u38 38),(R (R Z7158 u110 110) u111 111),(R u1 Z89 1)⟩,⟨(R u108 Z611 108),Z3472,(R (R Z7555 u110 110) u119 119),(R u108 Z611 108)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5780 u100 100),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z6882 u118 118) u128 128),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R u121 Z2980 121),(R Z7209 u110 110),(R (R Z192 u72 72) u100 100)⟩,⟨Z685,Z3743,(R (R (R Z7841 u110 110) u118 118) u128 128),Z685⟩,⟨Z1148,(R Z6725 u110 110),Z1148,Z1148⟩,⟨(R u101 Z2320 101),(R Z6917 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3178,(R (R Z7304 u80 80) u118 118),(R Z322 u8 8)⟩,⟨(R (R Z773 u80 80) u111 111),Z3817,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1354,(R Z6758 u110 110),Z1354,Z1354⟩,⟨(R u121 Z2529 121),(R (R Z7030 u111 111) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10925 ok10925)
