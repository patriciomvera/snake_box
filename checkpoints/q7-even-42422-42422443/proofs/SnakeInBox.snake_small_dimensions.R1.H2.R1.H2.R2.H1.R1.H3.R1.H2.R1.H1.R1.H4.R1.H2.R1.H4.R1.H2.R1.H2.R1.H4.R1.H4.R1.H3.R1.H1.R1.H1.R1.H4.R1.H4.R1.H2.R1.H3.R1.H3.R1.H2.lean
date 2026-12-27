import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s48325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 88521357598865) (lf 1026927929907249210) (lf 88521357598865) (lf 88521357598865)) (node (lf 7084401006900703232156) (lf 792708304630841352) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13134604257418382426180) (lf 5903597691702104670220) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7379382255801213173892) (lf 3293521) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12483674284) (lf 810733704497758236) (lf 12483674284) (lf 12483674284)) (node (lf 55531042054213) (lf 1112477078420455438) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429734148749317144620) (lf 7305757407988951777294) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 188435) (lf 107212585435160) (lf 188435) (lf 188435)) (node (lf 97318524493969) (lf 6346436651858344083484) (lf 97318524493969) (lf 97318524493969)) (node (lf 1925315) (lf 846773490995847216) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 7305757426680649449520) (lf 2056371) (lf 2056371))) (node (node (lf 981871590655615122) (lf 1080950779504255006) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 864783495485456424) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 1062963869255565392) (lf 14430134471) (lf 14430134471)) (lf 16980484285))) (node (node (node (lf 73733) (lf 3309873) (lf 73733) (lf 73733)) (node (lf 15369412777) (lf 109964249792584) (lf 15369412777) (lf 15369412777)) (node (lf 12953575611) (lf 936847137911209992) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 7231844329804901122060) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095555379332) (lf 3539301) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1941677) (lf 1080950781652107294) (lf 1941677) (lf 1941677)) (node (lf 98531217785703672605851654) (lf 806232304564568090) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 7231844337501482516506) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981059645553180690) (lf 125357412974692) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8855234388183685070992) (lf 7379562406379015110684) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7449747535) (lf 1062946277069520944) (lf 7449747535) (lf 7449747535)) (node (lf 16980549845) (lf 8707746011679214305340) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914654638235) (lf 1026927928699289640) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845873339) (lf 900814491527741484) (lf 16845873339) (lf 16845873339)) (node (lf 745499) (lf 8707493781512778776584) (lf 745499) (lf 745499)) (lf 16980517057))) (node (node (node (lf 1543626759) (lf 3309885) (lf 1543626759) (lf 1543626759)) (node (lf 11745435815) (lf 125357412614240) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568176) (lf 720652914179440652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503794345) (lf 7305793435686459179020) (lf 15503794345) (lf 15503794345))) (node (node (lf 783713206245908614) (lf 3457393) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060967) (lf 1080962876280012852) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512069) (lf 1112503467505221658) (lf 13490512069) (lf 13490512069)) (node (lf 62129722499121) (lf 7305793443383040573466) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642887) (lf 107212585041944) (lf 14429642887) (lf 14429642887)) (node (lf 16443220149) (lf 9297915704756752678942) (lf 16443220149) (lf 16443220149)) (node (lf 1513271052884099144) (lf 1062952874139287612) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8523849851) (lf 1062958371093446726) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595983) (lf 1035935128222482476) (lf 2080595983) (lf 2080595983)) (node (lf 35738221977645) (lf 864793389479493690) (lf 35738221977645) (lf 35738221977645)) (node (lf 1135026967093543068) (lf 7674539163777948139528) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3211529))) (node (node (node (lf 40133852209159) (lf 3227975) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824393) (lf 131954482544752) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559201) (lf 936847138179645452) (lf 12953559201) (lf 12953559201)) (node (lf 8255299691) (lf 8707556835206096961550) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316510998665) (lf 3187075) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 1144031962760986710) (lf 1450033) (lf 1450033)) (node (lf 14027399305) (lf 1112496870838009888) (lf 14027399305) (lf 14027399305)) (node (lf 1007699) (lf 7231970441589584003104) (lf 1007699) (lf 1007699))) (node (node (lf 828750302635278472) (lf 1035935127148740636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466535) (lf 774711501327269928) (lf 1466535) (lf 1466535)) (node (lf 14430134419) (lf 1112518863486812228) (lf 14430134419) (lf 14430134419)) (lf 68727732019261)) (node (node (lf 18144022470681) (lf 1144021519413788718) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 98418102820912) (lf 103916399665325) (lf 103916399665325)) (node (lf 12913288357932333383710) (lf 7231970428395444469768) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3457315) (lf 548871) (lf 548871)) (node (lf 106113677893785) (lf 1135014320964337722) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 846751500763291656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 7674485122781442850828) (lf 15906676963) (lf 15906676963))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15704998062) (lf 1080949682140479516) (lf 15704998062) (lf 15704998062)) (node (lf 97926681115941660810297348) (lf 882803942785318926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091627) (lf 7305793436785970806798) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570256915) (lf 107212988088350) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849681) (lf 7379454319987958022172) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712333) (lf 882802288551682096) (lf 1712333) (lf 1712333)) (node (lf 9224480056518695862450) (lf 7305793455477668479024) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 14430150857) (lf 135803645575248) (lf 14430150857) (lf 14430150857)) (lf 16980549821))) (node (node (node (lf 565253) (lf 3424565) (lf 565253) (lf 565253)) (node (lf 98967590600836) (lf 109964249989192) (lf 98967590600836) (lf 98967590600836)) (node (lf 12819325103) (lf 1062947927477813256) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 720652913575460876) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 783718703803252776) (lf 12685025453) (lf 12685025453)) (node (lf 7896134315035445444742) (lf 806241100657721370) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324271) (lf 720660610156855322) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838675991) (lf 131954482741360) (lf 5838675991) (lf 5838675991)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 135801498091568) (lf 5302181903) (lf 5302181903)) (node (lf 16443416757) (lf 891816087694917692) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861595) (lf 92367030345768) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150620029082) (lf 9371909854331165917228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056411) (lf 6493893499862860808200) (lf 2056411) (lf 2056411)) (lf 139654890127552))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583082487942) (lf 131954482479200) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11806208974138999439392) (lf 792710508217499660) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16174882985) (lf 7674737324360576057356) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354310790) (lf 3391859) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 61026049777679) (lf 900825488254632000) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399367) (lf 98416626352154) (lf 14027399367) (lf 14027399367)) (node (lf 16175177905) (lf 7674737332057157451802) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143619768329) (lf 756690503801831452) (lf 18143619768329) (lf 18143619768329)) (node (lf 466983) (lf 9371720695450234617886) (lf 466983) (lf 466983)) (node (lf 132505178595473) (lf 135802303397948) (lf 132505178595473) (lf 132505178595473)) (lf 8523833435)) (node (node (lf 105014166282395) (lf 1135014320024813612) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311917) (lf 9371846814931498893376) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510305311) (lf 6936696422425988169736) (lf 6510305311) (lf 6510305311)) (lf 3326217))) (node (node (node (lf 9740061028098481635332) (lf 3490121) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653513) (lf 139651063988344) (lf 11879653513) (lf 11879653513)) (node (lf 12953460897) (lf 1062947927746248716) (lf 12953460897) (lf 12953460897)) (node (lf 1925347) (lf 7231844330904412749838) (lf 1925347) (lf 1925347))) (node (node (lf 114910844559501) (lf 3416479) (lf 114910844559501) (lf 114910844559501)) (node (lf 62125695688745) (lf 139647641436256) (lf 62125695688745) (lf 62125695688745)) (node (lf 876623) (lf 1112497970349654048) (lf 876623) (lf 876623)) (node (lf 679987) (lf 846764698258341920) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 1135014318951071772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023615) (lf 7084360464600666636328) (lf 2023615) (lf 2023615)) (node (lf 5704933445) (lf 936857579513495603) (lf 5704933445) (lf 5704933445)) (lf 1711436586065690684)) (node (node (lf 53328528793625) (lf 954870335466537012) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 630578722608611336) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556703776) (lf 846751504118808584) (lf 193520556703776) (lf 193520556703776)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 864779649745649816) (lf 1026927930309902400) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592287) (lf 882803942382665736) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 6493947545257412608012) (lf 15906676963) (lf 15906676963))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 756691608480841758) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 936826793187762190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298240007368016167084) (lf 7674737325460087685134) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788618670227) (lf 95667175841838) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607917) (lf 7379472334386467536924) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906480325) (lf 891811144321777712) (lf 15906480325) (lf 15906480325)) (node (lf 8121131093) (lf 7674737344151785357360) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 878304193193394216) (lf 1946378253) (lf 1946378253)) (node (lf 12416524441) (lf 1144006672785539112) (lf 12416524441) (lf 12416524441)) (node (lf 117661972889752) (lf 5239505895649074839560) (lf 117661972889752) (lf 117661972889752)) (lf 69827243663423))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 125356406571140) (lf 1035944475614822484) (lf 125356406571140) (lf 125356406571140)) (node (lf 17114325167) (lf 98415418392584) (lf 17114325167) (lf 17114325167)) (node (lf 15504007367) (lf 7674638245168773726220) (lf 15504007367) (lf 15504007367))) (node (node (lf 9961593105864873598986) (lf 3244397) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 864785696119324716) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 1112492472388780058) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 7674638252865355120666) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 139651064135806) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 963856088607408156) (lf 417811) (lf 417811)) (node (lf 14027448519) (lf 1112496872717058108) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 7674737355146901635140) (lf 974935) (lf 974935))) (node (node (lf 846764701413228684) (lf 878297596391964716) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026781) (lf 1080958476622889004) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980287693) (lf 7674485120582419595272) (lf 16980287693) (lf 16980287693)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 1333096279248805926) (lf 1035953271707844708) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115691323553) (lf 1112492471449255948) (lf 106115691323553) (lf 106115691323553)) (node (lf 126459139653800) (lf 936825695689637900) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 114908697059469) (lf 3252619) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702695) (lf 1135012668878323776) (lf 11879702695) (lf 11879702695)) (node (lf 13490512009) (lf 792721503333777440) (lf 13490512009) (lf 13490512009)) (node (lf 1974481) (lf 936833392271032346) (lf 1974481) (lf 1974481))) (node (node (lf 31338296188937) (lf 878300893853155356) (lf 31338296188937) (lf 31338296188937)) (node (lf 319511) (lf 1035914782559698974) (lf 319511) (lf 319511)) (node (lf 8855378520966094717072) (lf 1112497972765573188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980599019)) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 109959216627784) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510207007) (lf 8707583853505326350344) (lf 6510207007) (lf 6510207007)) (lf 3260685))) (node (node (node (lf 9740205152083657170950) (lf 3244363) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384585) (lf 864774701003046936) (lf 1384585) (lf 1384585)) (node (lf 581699) (lf 98415686828044) (lf 581699) (lf 581699)) (node (lf 62129722712109) (lf 720654013087088654) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 114910844690577) (lf 3383707) (lf 114910844690577) (lf 114910844690577)) (node (lf 62126769446957) (lf 9371648634557661675544) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695949) (lf 1112503467907874848) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 882793495277371424) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 878304192522305566) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361316282518) (lf 9371756729744811786280) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295916741) (lf 1062958375723958342) (lf 14295916741) (lf 14295916741)) (lf 16980598973)) (node (node (lf 53330676293657) (lf 1080971125033140276) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 639585921863368712) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913024035) (lf 882780301137838088) (lf 6913024035) (lf 6913024035)) (lf 3490073)))) (node (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 1306097771362959395) (lf 107215269593152) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8523341883) (lf 891811141637423112) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 8707556834106585333772) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 900806796556959774) (lf 11879686285) (lf 11879686285)) (node (lf 1630279) (lf 1062947927880466446) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 936826795201265678) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687641) (lf 107215269789760) (lf 5704687641) (lf 5704687641)) (node (lf 132503030800529) (lf 8855220867485170778140) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906480269) (lf 936845487502917680) (lf 15906480269) (lf 15906480269)) (node (lf 8389566517) (lf 936845486898937904) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093911069) (lf 900812289282998283) (lf 4093911069) (lf 4093911069)) (node (lf 94905178124558541550665754) (lf 837764095133827116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14228717720) (lf 6936606350433440595976) (lf 14228717720) (lf 14228717720)) (lf 140204511772862))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 6912548903) (lf 1026938375871692886) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 806229005090111500) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023753) (lf 7305757406889440149516) (lf 15504023753) (lf 15504023753))) (node (node (lf 96217938927759) (lf 3211631) (lf 96217938927759) (lf 96217938927759)) (node (lf 15906218125) (lf 95667176276014) (lf 15906218125) (lf 15906218125)) (node (lf 44535120437257) (lf 1112496870435356698) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 7305757414586021543962) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 864774695634010123) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 1144000075715575836) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 936852084572684348) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 936856482015215684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18144022421519) (lf 900827139401121836) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860085) (lf 864790090944610356) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553096569036) (lf 6493947543058389352456) (lf 138553096569036) (lf 138553096569036)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 1333096279248805896) (lf 1080990367493259366) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 106115557171361) (lf 891811141905858572) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449976939) (lf 6936669404126758780942) (lf 7449976939) (lf 7449976939))) (node (node (lf 97317584773263) (lf 3449251) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015240155279) (lf 1135017066924834888) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490495625) (lf 1112492472791433248) (lf 13490495625) (lf 13490495625)) (node (lf 1007733) (lf 7305703374689027883040) (lf 1007733) (lf 1007733))) (node (node (lf 101715631349897) (lf 954870333855924252) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 1144001175227203614) (lf 1515687) (lf 1515687)) (node (lf 5839167571) (lf 1112503470323793988) (lf 5839167571) (lf 5839167571)) (lf 17114816699)) (node (node (lf 855771900802187406) (lf 1035935128356700206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 106115557187765) (lf 1144024264971583560) (lf 106115557187765) (lf 106115557187765)) (node (lf 8523571231) (lf 7305703361494888349704) (lf 8523571231) (lf 8523571231)) (lf 3211535))) (node (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 1080947483117223960) (lf 12416524425) (lf 12416524425)) (node (lf 1630403) (lf 1112473779885522958) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 7674638246268285353998) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7674638256168252850316) (lf 109964249595915) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124835161333678124) (lf 7895918118056491204636) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1695939) (lf 1112518861070893088) (lf 1695939) (lf 1695939)) (node (lf 2023635) (lf 8707800039481580060704) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 963877533244899358) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 108859638005830) (lf 1761367) (lf 1761367)) (lf 16980549869)) (node (node (lf 10625756967207516209176) (lf 878307492936286266) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103915996946589) (lf 720650710592782344) (lf 103915996946589) (lf 103915996946589)) (node (lf 1053968771944571074) (lf 8707800026287440527368) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 1035935129162006586) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 806241099449761800) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1603345246266892386) (lf 6493893502061884063756) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 7379454313395251101828) (lf 3342673) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15704899756) (lf 900805697045331996) (lf 15704899756) (lf 15704899756)) (node (lf 55530236715013) (lf 806241099852414990) (lf 55530236715013) (lf 55530236715013)) (node (lf 13429788193594314407980) (lf 7674692289463813898254) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 221203) (lf 85771571191836) (lf 221203) (lf 221203)) (node (lf 132503030849705) (lf 6641584557038233780252) (lf 132503030849705) (lf 132503030849705)) (node (lf 1925339) (lf 846775148047990832) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 7674692308155511570480) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952629915) (lf 1080971123556745246) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 9298023796645367906344) (lf 8120639529) (lf 8120639529)) (node (lf 14430134423) (lf 1112518864292118608) (lf 14430134423) (lf 14430134423)) (lf 2072765))) (node (node (node (lf 4630585349) (lf 3326257) (lf 4630585349) (lf 4630585349)) (node (lf 12148121733) (lf 1026930679290298440) (lf 12148121733) (lf 12148121733)) (node (lf 12953575599) (lf 936823497270362120) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 7305631306099873546252) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992653) (lf 86871083253790) (lf 12684992653) (lf 12684992653)) (node (lf 98531217821735768159698950) (lf 720660610760835098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 7305631313796454940698) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553131524) (lf 126456924602470) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8855301943827497320592) (lf 7822284264148849655836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436465167) (lf 1112518862144634928) (lf 5436465167) (lf 5436465167)) (node (lf 16980549813) (lf 882808888440160316) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813403) (lf 1035935127954047016) (lf 10805813403) (lf 10805813403)) (node (lf 138001394393243) (lf 9371846803936382615596) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 630578722004631560) (lf 6107586587) (lf 6107586587)) (lf 17047716080))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 126456924258400) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568160) (lf 1112477078286237708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175112393) (lf 7674728317161321299980) (lf 16175112393) (lf 16175112393))) (node (node (lf 927828394321764486) (lf 3482023) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34637904994319) (lf 864793392700719162) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512069) (lf 1062947928685772826) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792661942320) (lf 7674728324857902694426) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 1253401) (lf 1253401)) (node (lf 1098981675520925874) (lf 7895981169550786134046) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1513271053890756686) (lf 1112518862949941308) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389615707) (lf 1062963868651585616) (lf 8389615707) (lf 8389615707))) (node (node (lf 2080563215) (lf 1080958476085649452) (lf 2080563215) (lf 2080563215)) (node (lf 35738221977629) (lf 8855301948771138011194) (lf 35738221977629) (lf 35738221977629)) (node (lf 138552693850268) (lf 8707556831907562078216) (lf 138552693850268) (lf 138552693850268)) (lf 3227913))) (node (node (node (lf 40134925950983) (lf 3342663) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879653543) (lf 1135039060579942512) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 936825696293617676) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726115) (lf 693632415322816526) (lf 15906726115) (lf 15906726115))) (node (node (lf 114908697043081) (lf 3219847) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365801) (lf 131951059927136) (lf 26941189365801) (lf 26941189365801)) (node (lf 1646729) (lf 891800691847618592) (lf 1646729) (lf 1646729)) (node (lf 1007667) (lf 7305757417884556427296) (lf 1007667) (lf 1007667))) (node (node (lf 1269787) (lf 1080949679992627228) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 774711502937882664) (lf 1466519) (lf 1466519)) (node (lf 14698569875) (lf 107759522054195) (lf 14698569875) (lf 14698569875)) (lf 68727329366077)) (node (node (lf 35736342749213) (lf 878304193998700596) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 16576790579) (lf 103916399665309) (lf 103916399665309)) (node (lf 12913288357932064948254) (lf 7305757404690416893960) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 900827140743299136) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808193998979228) (lf 846775145363636232) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15369789637) (lf 8707502790911056789516) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3539287) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 85771571626012) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 1112496869630050318) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307900350637) (lf 7674728318260832927758) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10403111059) (lf 107213659177000) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766697) (lf 8855193845887406506012) (lf 106114751766697) (lf 106114751766697)) (node (lf 15906513101) (lf 882803945067020336) (lf 15906513101) (lf 15906513101)) (node (lf 2007157) (lf 7674728336952530599984) (lf 2007157) (lf 2007157))) (node (node (lf 2214830107) (lf 878296496611885096) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 1134999473396383784) (lf 12416622745) (lf 12416622745)) (node (lf 14430150809) (lf 129749754937395) (lf 14430150809) (lf 14430150809)) (lf 16980484285))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9463472261) (lf 9463472261)) (node (lf 125356406571176) (lf 1135017070347386952) (lf 125356406571176) (lf 125356406571176)) (node (lf 12819325087) (lf 1062924286836965384) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 6936768482219049484300) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 25840603750407) (lf 3539303) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879686285) (lf 864783497096069160) (lf 11879686285) (lf 11879686285)) (node (lf 8486430125394151096454) (lf 792718204798894106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291503) (lf 6936768489915630878746) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080563219) (lf 13087408248) (lf 2080563219) (lf 2080563219)) (node (lf 434227) (lf 900805693824106524) (lf 434227) (lf 434227)) (node (lf 909391) (lf 882808885621522483) (lf 909391) (lf 909391)) (node (lf 991351) (lf 8707800054874742849596) (lf 991351) (lf 991351))) (node (node (lf 10805813389) (lf 107213658980392) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 1080958476085887020) (lf 1548349) (lf 1548349)) (node (lf 1794203) (lf 6936615357632695353352) (lf 1794203) (lf 1794203)) (lf 17047617728))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 13087211616) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 1112485874379390988) (lf 106115691421873) (lf 106115691421873)) (node (lf 131956832239816) (lf 8707754992490189996044) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 79724190736521) (lf 3424627) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123585039) (lf 105562780729408) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455614601) (lf 135800021696538) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177937) (lf 8707755000186771390490) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214797321) (lf 878294296783290396) (lf 2214797321) (lf 2214797321)) (node (lf 516147) (lf 864777996316704798) (lf 516147) (lf 516147)) (node (lf 132505178546321) (lf 891820483057057843) (lf 132505178546321) (lf 132505178546321)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 1144021519279570988) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311901) (lf 1135012667535917120) (lf 68723839311901) (lf 68723839311901)) (node (lf 8523620439) (lf 7231844327605877866504) (lf 8523620439) (lf 8523620439)) (lf 3178765))) (node (node (node (lf 9740205143286557491204) (lf 3539273) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1450153) (lf 702645114417414168) (lf 1450153) (lf 1450153)) (node (lf 7121298999747529801888) (lf 1062926485860220940) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056427) (lf 7305631307199385174030) (lf 2056427) (lf 2056427))) (node (node (lf 97317584773257) (lf 3441021) (lf 97317584773257) (lf 97317584773257)) (node (lf 62126769446959) (lf 1080989264559079524) (lf 62126769446959) (lf 62126769446959)) (node (lf 647179) (lf 936836688792412192) (lf 647179) (lf 647179)) (node (lf 111830139851395718072385586) (lf 7305793446681575456800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 878294296917508126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1368215) (lf 810740298346299432) (lf 1368215) (lf 1368215)) (node (lf 7852433477) (lf 936857586157355078) (lf 7852433477) (lf 7852433477)) (lf 1711436585663037500)) (node (node (lf 53330676293663) (lf 107214464090164) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 1112466082901360648) (lf 139100906021021) (lf 139100906021021)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 1035935129564659776) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8523358271) (lf 882780301741817864) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 7231817308207136849932) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206980094170578948) (lf 3342687) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59927477723149) (lf 774706006990356510) (lf 59927477723149) (lf 59927477723149)) (node (lf 8412634141899923931268) (lf 936847138313863182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 8707754993589701623822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704458259) (lf 107214061830190) (lf 5704458259) (lf 5704458259)) (node (lf 132503030833297) (lf 8855211860285916020764) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758931085) (lf 1112497971423395888) (lf 13758931085) (lf 13758931085)) (node (lf 8121131061) (lf 8707755012281399296048) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 864783491727163403) (lf 4093878299) (lf 4093878299)) (node (lf 864792845361676440) (lf 9372080988917983051816) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14363033752) (lf 5682227753418909384712) (lf 14363033752) (lf 14363033752)) (lf 8523735103))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 116561319755860) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 135798813736968) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 8707655913298387664908) (lf 15503777959) (lf 15503777959))) (node (node (lf 81605370723245044522893318) (lf 3309933) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 900814493138354220) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453701) (lf 882790193923776538) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332567638062) (lf 8707655920994969059354) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 8855401011470265925660) (lf 1482931) (lf 1482931)) (node (lf 14027448463) (lf 1112497972228702268) (lf 14027448463) (lf 14027448463)) (node (lf 2089207) (lf 8707755023276515573828) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 68723839311931) (lf 9372026947921477763116) (lf 68723839311931) (lf 68723839311931)) (node (lf 14295867549) (lf 8707502788712033533960) (lf 14295867549) (lf 14295867549)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 1333091880732508168) (lf 1080989267981631588) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12953575601) (lf 882803942651101196) (lf 12953575601) (lf 12953575601)) (node (lf 131956832010408) (lf 1062926485256241164) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 88520417992841) (lf 3375481) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819243183) (lf 109960827240520) (lf 12819243183) (lf 12819243183)) (node (lf 14027399365) (lf 1112485875721568288) (lf 14027399365) (lf 14027399365)) (node (lf 1974449) (lf 1062934181837635610) (lf 1974449) (lf 1974449))) (node (node (lf 10330428900450345598984) (lf 878304192388087836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123072213014) (lf 1080950779504492574) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1080978823360118928) (lf 936856480001851443) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 900827139535339566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95507501207548606221221916) (lf 1144024264971386952) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8523620383) (lf 720650714552205320) (lf 8523620383) (lf 8523620383)) (lf 3293453))) (node (node (node (lf 9740205152083657170948) (lf 3260747) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716705222793) (lf 900803498022076440) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 76973800800268) (lf 680003) (lf 680003)) (node (lf 59930565189677) (lf 6936768483318561112078) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 62126769446953) (lf 6346391613663047041048) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679555) (lf 1062937480237834272) (lf 1679555) (lf 1679555)) (node (lf 2007251) (lf 7674737335355692335136) (lf 2007251) (lf 2007251))) (node (node (lf 87421711769747) (lf 878307491057238046) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 1745093) (lf 1112518863621029958) (lf 1745093) (lf 1745093)) (lf 16980599021)) (node (node (lf 10625612834976808796184) (lf 107214464286772) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 1112467182413004808) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023779) (lf 7674737322161552801800) (lf 15504023779) (lf 15504023779)) (lf 3162395)))) (node (node (node (node (lf 106662426886276) (lf 3178801) (lf 106662426886276) (lf 106662426886276)) (node (lf 12148121769) (lf 1135014321366990912) (lf 12148121769) (lf 12148121769)) (node (lf 4228243487) (lf 891787500996575240) (lf 4228243487) (lf 4228243487)) (node (lf 2007269) (lf 693631315811188748) (lf 2007269) (lf 2007269))) (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906250925) (lf 963857191340261406) (lf 15906250925) (lf 15906250925)) (node (lf 56630687899719) (lf 1112518859862933518) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 1062927584767868942) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5704687645) (lf 109960827043851) (lf 5704687645) (lf 5704687645)) (node (lf 132504104607889) (lf 810733701276532764) (lf 132504104607889) (lf 132504104607889)) (node (lf 1695823) (lf 1112503468981616688) (lf 1695823) (lf 1695823)) (node (lf 7852564565) (lf 1062946276465541168) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537319477261) (lf 900827139132686376) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751532957909018) (lf 7379562415175108132908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (lf 17114833137))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1543577607) (lf 1543577607)) (node (lf 3154436131) (lf 1035945575126450262) (lf 3154436131) (lf 3154436131)) (node (lf 35738222010417) (lf 1112473779751305228) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504023721) (lf 7674692288364302270476) (lf 15504023721) (lf 15504023721))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 130304812884109) (lf 864790094165835828) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477224663142154248) (lf 891811142845382682) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 62129856946257) (lf 7674692296060883664922) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429642899) (lf 864774695835664408) (lf 14429642899) (lf 14429642899)) (node (lf 11363716799950966136882) (lf 9372026939125384740892) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 62128917192777) (lf 1112503469786923068) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583224) (lf 1062957271581818948) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2214846487) (lf 954870334929666092) (lf 2214846487) (lf 2214846487)) (node (lf 33539064438813) (lf 900818887963639860) (lf 33539064438813) (lf 33539064438813)) (node (lf 119860996178076) (lf 6936669400828223897608) (lf 119860996178076) (lf 119860996178076)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 126456924405862) (lf 11879653543) (lf 11879653543)) (node (lf 12953559225) (lf 891789700019830796) (lf 12953559225) (lf 12953559225)) (node (lf 7315742819) (lf 7231817309306648477710) (lf 7315742819) (lf 7315742819))) (node (node (lf 114909770817679) (lf 3473785) (lf 114909770817679) (lf 114909770817679)) (node (lf 11745419407) (lf 1144024266179592264) (lf 11745419407) (lf 11745419407)) (node (lf 13490495625) (lf 882793492458659872) (lf 13490495625) (lf 13490495625)) (node (lf 958547) (lf 7674638256163890004000) (lf 958547) (lf 958547))) (node (node (lf 10805780617) (lf 963877533110681628) (lf 10805780617) (lf 10805780617)) (node (lf 1515671) (lf 9372026940224896368670) (lf 1515671) (lf 1515671)) (node (lf 6107603027) (lf 1062957271447273523) (lf 6107603027) (lf 6107603027)) (lf 16846119099)) (node (node (lf 855771900802154638) (lf 1080971124630487086) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557187757) (lf 9372081006510169096264) (lf 106115557187757) (lf 106115557187757)) (node (lf 8523538463) (lf 7674638242969750470664) (lf 8523538463) (lf 8523538463)) (lf 3244303))) (node (node (node (lf 110511187435657) (lf 3211601) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 1143997877900525592) (lf 12550791341) (lf 12550791341)) (node (lf 1728707) (lf 720654009127665678) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 8707655914397899292686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850312) (lf 13087014923) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11216124835161333678120) (lf 711654509474201628) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1794255) (lf 87968312614944) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 936836690805915680) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 107212987695134) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 9371783751342576058408) (lf 4362543145) (lf 4362543145)) (node (lf 5839151175) (lf 135802974486598) (lf 5839151175) (lf 5839151175)) (lf 2072821)) (node (node (lf 88521357631641) (lf 900827140340645946) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971885) (lf 806232303356608520) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 936823496666382344) (lf 1876069) (lf 1876069)) (lf 3326235))))) (node (node (node (node (node (lf 90119) (lf 3359011) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 1080971125435793466) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697948) (lf 792708309194244104) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1603345245797105732) (lf 7231763265011608305676) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7379454317793297612932) (lf 3391829) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124076) (lf 954848892573876252) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953868501719538221060) (lf 1112485874513608718) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788191944845590572) (lf 8707709957593427836942) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 679955) (lf 107212853870620) (lf 679955) (lf 679955)) (node (lf 106114751783057) (lf 6862945485923151052828) (lf 106114751783057) (lf 106114751783057)) (node (lf 1053962173398220994) (lf 846773494955343920) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1859763) (lf 8707709976285125509168) (lf 1859763) (lf 1859763))) (node (node (lf 981886983818403986) (lf 107212987891742) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 9371810772940340330536) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 114356591919155) (lf 14430036119) (lf 14430036119)) (lf 16980549869))) (node (node (node (lf 106501) (lf 3375413) (lf 106501) (lf 106501)) (node (lf 15369412781) (lf 1035937878545055816) (lf 15369412781) (lf 15369412781)) (node (lf 12953575583) (lf 1112503466297262088) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 7674566187574735667212) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453732493) (lf 3408231) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906349229) (lf 1144001176435408926) (lf 15906349229) (lf 15906349229)) (node (lf 127008023060679) (lf 1112477079225761818) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574767) (lf 7674566195271317061658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981059645553180676) (lf 131951059927051) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 8855301943827497287824) (lf 864776896805077020) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 647239) (lf 96764405637168) (lf 647239) (lf 647239)) (node (lf 16443547861) (lf 7674737350748855124028) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386186381) (lf 1080971124227833896) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 8855392013067104190508) (lf 12819325083) (lf 12819325083)) (node (lf 8255135771) (lf 5682236760618164142088) (lf 8255135771) (lf 8255135771)) (lf 139654890127552))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 15503581351) (lf 131948912312331) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779502624) (lf 792710503654096908) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175112361) (lf 8707745985290935238668) (lf 16175112361) (lf 16175112361))) (node (node (lf 927837190414786694) (lf 3506545) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 61027123601455) (lf 102264245846074) (lf 61027123601455) (lf 61027123601455)) (node (lf 110514274869385) (lf 1112518860668239898) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974509) (lf 8707745992987516633114) (lf 1974509) (lf 1974509))) (node (node (lf 2214797335) (lf 107212585238552) (lf 2214797335) (lf 2214797335)) (node (lf 466995) (lf 774706003769131038) (lf 466995) (lf 466995)) (node (lf 1513271053890756680) (lf 103361475477555) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615675)) (node (node (lf 88521357615255) (lf 1080971124496269356) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 9371846811632964010042) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510305367) (lf 693629116787933192) (lf 6510305367) (lf 6510305367)) (lf 3260681))) (node (node (node (lf 22541666164741) (lf 3375433) (lf 22541666164741) (lf 22541666164741)) (node (lf 11342766217) (lf 1144046259834699888) (lf 11342766217) (lf 11342766217)) (node (lf 12953526449) (lf 1112503466565697548) (lf 12953526449) (lf 12953526449)) (node (lf 16846266603) (lf 6493974567954688507918) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773261) (lf 3375485) (lf 97317584773261) (lf 97317584773261)) (node (lf 62125695688749) (lf 9664659552) (lf 62125695688749) (lf 62125695688749)) (node (lf 647235) (lf 891811143248035872) (lf 647235) (lf 647235)) (node (lf 811091) (lf 7674692299359418548256) (lf 811091) (lf 811091))) (node (node (lf 32437673631771) (lf 1080971123422527516) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 9297933724652820332584) (lf 1564839) (lf 1564839)) (node (lf 8043744303020015894674) (lf 107764152909892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020088513050675347516)) (node (node (lf 53328528793629) (lf 878307492533633076) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 630578718045208584) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288354633530064926) (lf 7674692286165279014920) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408169) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 954870336271843392) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592315) (lf 846751504722788360) (lf 4362592315) (lf 4362592315)) (node (lf 1876195) (lf 639588120282644492) (lf 1876195) (lf 1876195))) (node (node (lf 122891) (lf 3162463) (lf 122891) (lf 122891)) (node (lf 33538393350157) (lf 1134992877669023772) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377182341) (lf 891811142040076302) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104396091621) (lf 8707745986390446866446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 94567664214060) (lf 14161207443) (lf 14161207443)) (node (lf 97318390276241) (lf 9297915703657241051164) (lf 97318390276241) (lf 97318390276241)) (node (lf 14027432077) (lf 882802291974373424) (lf 14027432077) (lf 14027432077)) (node (lf 8389599349) (lf 8707746005082144538672) (lf 8389599349) (lf 8389599349))) (node (node (lf 18143888236557) (lf 878297596123529256) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 1080956277599633448) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 129754385465452) (lf 14295834777) (lf 14295834777)) (lf 2089087))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 125355869667460) (lf 1144024269602144328) (lf 125355869667460) (lf 125355869667460)) (node (lf 17114325179) (lf 1112518859460280328) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219110) (lf 7231916387398939181068) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9961593097067773902854) (lf 3178861) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906250925) (lf 900812294115098664) (lf 15906250925) (lf 15906250925)) (node (lf 8486466154191170060422) (lf 1112485875318915098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110621361578709332567834702) (lf 7231916395095520575514) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5838725143) (lf 138551552508028) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 8855337961075482624028) (lf 483379) (lf 483379)) (node (lf 647183) (lf 882808893070671932) (lf 647183) (lf 647183)) (node (lf 1040503) (lf 936852083968704572) (lf 1040503) (lf 1040503))) (node (node (lf 12684894365) (lf 1135014319756378152) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 94566053838892) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 7231763262812585050120) (lf 14698569883) (lf 14698569883)) (lf 16913400000))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 138551552344160) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691421857) (lf 846753699786547212) (lf 106115691421857) (lf 106115691421857)) (node (lf 131956832239784) (lf 891789699415851020) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 88520417992845) (lf 3473779) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142112670088899641358) (lf 1080969473349779520) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646791) (lf 792721498770374688) (lf 1646791) (lf 1646791)) (node (lf 16175177905) (lf 891797395997245466) (lf 16175177905) (lf 16175177905))) (node (node (lf 3825475609) (lf 878297595318222876) (lf 3825475609) (lf 3825475609)) (node (lf 417831) (lf 9371810767442782191646) (lf 417831) (lf 417831)) (node (lf 1080978823360118984) (lf 891820490371940420) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8255266875)) (node (node (lf 105014166282383) (lf 878300895061114926) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 9298239982621621616704) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510272543) (lf 7305631303900850290696) (lf 6510272543) (lf 6510272543)) (lf 3195149))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524425) (lf 711652313672171544) (lf 12416524425) (lf 12416524425)) (node (lf 1597507) (lf 1112518859728715788) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 7674566188674247294990) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817673) (lf 3539325) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416605737) (lf 131951059992688) (lf 35737416605737) (lf 35737416605737)) (node (lf 876635) (lf 936847139521822752) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 7674728328156437577760) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 878297595452440606) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023591) (lf 810740299956912168) (lf 2023591) (lf 2023591)) (node (lf 1531287650685304900) (lf 936857582130823238) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16980599021)) (node (node (lf 53328528777241) (lf 1026927929504596020) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138605) (lf 639585917299965960) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (lf 3227927)))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 1080969471201927232) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4228341807) (lf 1112496869227397128) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 7305604284502109274124) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988890263601156) (lf 3440993) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1450157) (lf 810734804009386014) (lf 1450157) (lf 1450157)) (node (lf 8412670170696942895236) (lf 936826795805245454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368015970476) (lf 891790798927478798) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3557007385) (lf 107214464483380) (lf 3557007385) (lf 3557007385)) (node (lf 106114751733905) (lf 9371720694350722990108) (lf 106114751733905) (lf 106114751733905)) (node (lf 1941709) (lf 936845484885434416) (lf 1941709) (lf 1941709)) (node (lf 8389566565) (lf 891809490625151024) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 864783491928686632) (lf 33537051025421) (lf 33537051025421)) (node (lf 1531963) (lf 810742497369554988) (lf 1531963) (lf 1531963)) (node (lf 117661972889752) (lf 5903588682303826657288) (lf 117661972889752) (lf 117661972889752)) (lf 14093884496544902529086))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 1135023667417153620) (lf 2751782947) (lf 2751782947)) (node (lf 1581121) (lf 806222408020246540) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 792710507613519884) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 12684992653) (lf 1080958478233501740) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 882803943590625306) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 792718204194914330) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893319) (lf 878296495538143256) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 9371909845535072895004) (lf 1532083) (lf 1532083)) (node (lf 13893165199) (lf 936852081955274803) (lf 13893165199) (lf 13893165199)) (node (lf 2023655) (lf 891820485741428804) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 878304193461829676) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504365) (lf 9371846805035894243374) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980287645) (lf 639585921259388936) (lf 16980287645) (lf 16980287645)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 1333096278779019272) (lf 125357412778084) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12953575585) (lf 1112496869495832588) (lf 12953575585) (lf 12953575585)) (node (lf 131956697792680) (lf 5903651735997144842254) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 97316511015049) (lf 3408249) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702671) (lf 1080973871396290632) (lf 11879702671) (lf 11879702671)) (node (lf 14027399365) (lf 846764694902824992) (lf 14027399365) (lf 14027399365)) (node (lf 16174948529) (lf 6936768493214165762080) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780631) (lf 878307490923020316) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 86869472444446) (lf 1515699) (lf 1515699)) (node (lf 1080978823360086160) (lf 936856486645727300) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16980598971)) (node (node (lf 720663361889681550) (lf 954870335063883822) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 95509714830349899919622172) (lf 9371972920119112007752) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8523571287) (lf 6936768480020026228744) (lf 8523571287) (lf 8523571287)) (lf 3326221))) (node (node (node (lf 84122371432583) (lf 3293515) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416589993) (lf 963853892805378072) (lf 12416589993) (lf 12416589993)) (node (lf 811075) (lf 135799082172428) (lf 811075) (lf 811075)) (node (lf 68726792478765) (lf 7231916388498450808846) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 91882494649641645491191848) (lf 8855211858086892765208) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1794253) (lf 1062947929088426016) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 8707755003485306273824) (lf 2056439) (lf 2056439))) (node (node (lf 102815008792731) (lf 900827138461597726) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543157) (lf 837761896110571560) (lf 4362543157) (lf 4362543157)) (node (lf 2007253) (lf 108859033698355) (lf 2007253) (lf 2007253)) (lf 139105067180221)) (node (node (lf 10625756950164884652056) (lf 1135014320561684532) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 806229004821676040) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772459235) (lf 8707754990291166740488) (lf 15772459235) (lf 15772459235)) (lf 3195163)))) (node (node (node (node (lf 1089541) (lf 3211569) (lf 1089541) (lf 1089541)) (node (lf 11611218053) (lf 954873085252239432) (lf 11611218053) (lf 11611218053)) (node (lf 8523341871) (lf 1112497968739041288) (lf 8523341871) (lf 8523341871)) (node (lf 1876165) (lf 6493974566855176880140) (lf 1876165) (lf 1876165))) (node (node (lf 95118293082253) (lf 3391845) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548461) (lf 86871083057182) (lf 1548461) (lf 1548461)) (node (lf 98531217821735768226848834) (lf 98415821045774) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826572574827) (lf 6493974574551758274586) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182836931263069306884) (lf 117660831580246) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 7084346957107568115856) (lf 837755299040804892) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5436465223) (lf 1062946276330856496) (lf 5436465223) (lf 5436465223)) (node (lf 7852564533) (lf 7305793462074738245692) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878285) (lf 954870334661230632) (lf 4093878285) (lf 4093878285)) (node (lf 12819341499) (lf 864785692898099244) (lf 12819341499) (lf 12819341499)) (node (lf 745555) (lf 7305541231908302716936) (lf 745555) (lf 745555)) (lf 17114833089))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 6912532515) (lf 1080981571400237142) (lf 6912532515) (lf 6912532515)) (node (lf 35738221944865) (lf 720652909616037900) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175128777) (lf 8707709956493916209164) (lf 16175128777) (lf 16175128777))) (node (node (lf 113811198713999) (lf 3309935) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 900818891184865332) (lf 1433647) (lf 1433647)) (node (lf 1477224663142137864) (lf 1112497969947000858) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 62129856946225) (lf 8707709964190497603610) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546503) (lf 878307490654584856) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 6862945487022662680606) (lf 12685090997) (lf 12685090997)) (node (lf 12396716473473078771784) (lf 1062952873400696883) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 206716307161144) (lf 8707800060372300988486) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 2214846479) (lf 107213927219244) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860077) (lf 9371846808334429126708) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553096568988) (lf 7231817306008113594376) (lf 138553096568988) (lf 138553096568988)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 1135033563021803622) (lf 11342766217) (lf 11342766217)) (node (lf 106115557105825) (lf 1112497969007476748) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255283307) (lf 7305604285601620901902) (lf 8255283307) (lf 8255283307))) (node (node (lf 114910844559503) (lf 3506553) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819226767) (lf 117657408634966) (lf 12819226767) (lf 12819226767)) (node (lf 1712329) (lf 882803943993278496) (lf 1712329) (lf 1712329)) (node (lf 958515) (lf 8707655924293503942688) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 107212853477404) (lf 12416458905) (lf 12416458905)) (node (lf 2023609) (lf 9372080983420424912926) (lf 2023609) (lf 2023609)) (node (lf 14430150867) (lf 1062957276212330564) (lf 14430150867) (lf 14430150867)) (lf 9372081034554964132026)) (node (node (lf 855771350710796430) (lf 107214061633582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557187741) (lf 1135039055815114848) (lf 106115557187741) (lf 106115557187741)) (node (lf 12913288357932333449294) (lf 8707655911099364409352) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3260687))) (node (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115117) (lf 711654512695427100) (lf 15772115117) (lf 15772115117)) (node (lf 1859779) (lf 806232303759261710) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 792711607125147662) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7674638256168252833928) (lf 13087211531) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124835161333661736) (lf 8855148809891132719132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1925327) (lf 98417029005344) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 1062937480372518944) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 1026927928028200990) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543129) (lf 7379562412976084877352) (lf 4362543129) (lf 4362543129)) (node (lf 5839052823) (lf 1062963868517138483) (lf 5839052823) (lf 5839052823)) (lf 16980549821)) (node (node (lf 88521357631633) (lf 954870335869190202) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905971869) (lf 720650715156185096) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930162520133) (lf 1062924286232985608) (lf 59930162520133) (lf 59930162520133)) (lf 3178785))))) (node (node (node (node (node (lf 155655) (lf 3391779) (lf 155655) (lf 155655)) (node (lf 88521223381137) (lf 107214866939962) (lf 88521223381137) (lf 88521223381137)) (node (lf 9298023808194401632412) (lf 1112485874110955528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1603345246266892356) (lf 7305550241306580729868) (lf 1603345246266892356) (lf 1603345246266892356))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15704998060) (lf 85771571429404) (lf 15704998060) (lf 15704998060)) (node (lf 11953940559313576148996) (lf 846775145766289422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314358828) (lf 846754802653691918) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1812127763) (lf 86871082819614) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 7084306414808068325404) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027432133) (lf 1112492473865175088) (lf 14027432133) (lf 14027432133)) (node (lf 1728691) (lf 846773494351364144) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621714) (lf 1135014319085289502) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 900812290893873192) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 114361222676560) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664527037))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 15369412741) (lf 1080973874818842696) (lf 15369412741) (lf 15369412741)) (node (lf 17114341567) (lf 1062924286098300936) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8707583855704349605900) (lf 1892455) (lf 1892455))) (node (node (lf 918828892453707908) (lf 3424615) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 774711504548495400) (lf 15906218125) (lf 15906218125)) (node (lf 8486466157489772093634) (lf 792718200235491354) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61030076833839) (lf 8707583863400931000346) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2080579607) (lf 131951059927107) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 8412580074508629049372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7449731143) (lf 98418102747184) (lf 7449731143) (lf 7449731143)) (node (lf 16443547829) (lf 8707755018878469062716) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361549) (lf 92367030124555) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 963864884700430380) (lf 16845856923) (lf 16845856923)) (node (lf 1794259) (lf 5903597689503081414664) (lf 1794259) (lf 1794259)) (lf 17047716032))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 15503515783) (lf 131948912312387) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238511067168) (lf 806241099718197260) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15369576617) (lf 882782500161093644) (lf 15369576617) (lf 15369576617))) (node (node (lf 927837191354318991) (lf 3359091) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61026184060943) (lf 1080966174814896186) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 84669777731610) (lf 14027399367) (lf 14027399367)) (node (lf 16175177937) (lf 882790196742488090) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910025) (lf 1135014318682636312) (lf 1677910025) (lf 1677910025)) (node (lf 516153) (lf 8855211861385427648542) (lf 516153) (lf 516153)) (node (lf 114912858284177) (lf 103366106398780) (lf 114912858284177) (lf 114912858284177)) (lf 8523833451)) (node (node (lf 88521357615247) (lf 107213927415852) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221912093) (lf 1135009369001033786) (lf 35738221912093) (lf 35738221912093)) (node (lf 8523620443) (lf 6493974564656153624584) (lf 8523620443) (lf 8523620443)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3408201) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416589993) (lf 138551552344184) (lf 12416589993) (lf 12416589993)) (node (lf 12953526433) (lf 1062926485121556492) (lf 12953526433) (lf 12953526433)) (node (lf 1941739) (lf 6936696425724523053070) (lf 1941739) (lf 1941739))) (node (node (lf 114909770817677) (lf 3391869) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622121) (lf 138548129792096) (lf 35737416622121) (lf 35737416622121)) (node (lf 745551) (lf 891800695136108576) (lf 745551) (lf 745551)) (node (lf 811059) (lf 8707709967489032486944) (lf 811059) (lf 811059))) (node (node (lf 32437673615379) (lf 107212853674012) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564823) (lf 6862999535715749363752) (lf 1564823) (lf 1564823)) (node (lf 1744981) (lf 135802840268868) (lf 1744981) (lf 1744981)) (lf 1711436586065756220)) (node (node (lf 35736342749209) (lf 900827139937992756) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 806221308240166920) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510223393) (lf 8707709954294892953608) (lf 6510223393) (lf 6510223393)) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 725166411895472272) (lf 107215269396544) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4362592303) (lf 882780298319126536) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 5903651734897633214476) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 221195) (lf 3211615) (lf 221195) (lf 221195)) (node (lf 59927477755949) (lf 1144000076923781148) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 1112497969141694478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298240007368016167116) (lf 882783599672721422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 107213927612460) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 6420241642551826022428) (lf 106114751766673) (lf 106114751766673)) (node (lf 1679557) (lf 1112496871911751728) (lf 1679557) (lf 1679557)) (node (lf 8121131109) (lf 882802291370393648) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537319477275) (lf 878300894658461736) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526425) (lf 1134999473396580392) (lf 12953526425) (lf 12953526425)) (node (lf 14363033800) (lf 135805524623468) (lf 14363033800) (lf 14363033800)) (lf 8523833455))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 125356406538372) (lf 116561319559252) (lf 125356406538372) (lf 125356406538372)) (node (lf 12819226783) (lf 74774173081608) (lf 12819226783) (lf 12819226783)) (node (lf 13208400238163494748198) (lf 7305703363693911605260) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9961593105863866925062) (lf 3195245) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 1080956279210246184) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489704943750) (lf 846775146571595802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110621361578709332567834670) (lf 7305703371390492999706) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517438318590189256710) (lf 139647641436171) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417827) (lf 9371846795140289593372) (lf 417827) (lf 417827)) (node (lf 7449731087) (lf 882808889044140092) (lf 7449731087) (lf 7449731087)) (node (lf 974951) (lf 1062952873535307836) (lf 974951) (lf 974951))) (node (node (lf 12684861581) (lf 1144021519011135528) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026797) (lf 1144008871808598060) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 7305550239107557474312) (lf 16846119067) (lf 16846119067)) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 139651063988320) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575613) (lf 846775145632071692) (lf 12953575613) (lf 12953575613)) (node (lf 1080990369708572840) (lf 8707800028486463782924) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 97316511015053) (lf 3539315) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567662002214) (lf 105562780926016) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512009) (lf 806241101060374560) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 8707800036183045177370) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410057) (lf 810733699330375708) (lf 3825410057) (lf 3825410057)) (node (lf 516135) (lf 9371846796239801221150) (lf 516135) (lf 516135)) (node (lf 941365585509941392) (lf 891820486345408580) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 878304193596047406) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 9371900862525073948744) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523620431) (lf 7674566185375712411656) (lf 8523620431) (lf 8523620431)) (lf 3244301))) (node (node (node (lf 79791760605869319544422404) (lf 3195211) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515689) (lf 774702708455473176) (lf 1515689) (lf 1515689)) (node (lf 565315) (lf 76973196337164) (lf 565315) (lf 565315)) (node (lf 62129722712165) (lf 8707583856803861233678) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 114910844559497) (lf 3359103) (lf 114910844559497) (lf 114910844559497)) (node (lf 62125695672361) (lf 1135039057157390448) (lf 62125695672361) (lf 62125695672361)) (node (lf 12175328519692063621130) (lf 936836691409895456) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056437) (lf 8707745996286051516448) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 878300893987373086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023575) (lf 9297969753449839362088) (lf 2023575) (lf 2023575)) (node (lf 1745107) (lf 1112503470458011718) (lf 1745107) (lf 1745107)) (lf 2072827)) (node (node (lf 53330676293661) (lf 1035935128759353396) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 806222407751811080) (lf 106115557138589) (lf 106115557138589)) (node (lf 6778806307) (lf 8707745983091911983112) (lf 6778806307) (lf 6778806307)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1597575) (lf 1597575)) (node (lf 864779649611399312) (lf 1080971125838446656) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 4228341791) (lf 891787497708085256) (lf 4228341791) (lf 4228341791)) (node (lf 1941733) (lf 7674539165976971395084) (lf 1941733) (lf 1941733))) (node (node (lf 1206988891270258698) (lf 3490145) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12685025453) (lf 864777999537930270) (lf 12685025453) (lf 12685025453)) (node (lf 8412670172895966150788) (lf 1112503466699915278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298226494919463764140) (lf 8707800029585975410702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704491033) (lf 107214867136570) (lf 5704491033) (lf 5704491033)) (node (lf 132504104607913) (lf 7379481341585722294300) (lf 132504104607913) (lf 132504104607913)) (node (lf 1679501) (lf 936847140595564592) (lf 1679501) (lf 1679501)) (node (lf 8389566549) (lf 8707800048277673082928) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214830093) (lf 878307491728326696) (lf 2214830093) (lf 2214830093)) (node (lf 11585104751533025091634) (lf 7379535393577343860780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14362935448) (lf 6493884492663606050824) (lf 14362935448) (lf 14362935448)) (lf 17114816703))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 117660831187030) (lf 3154452519) (lf 3154452519)) (node (lf 35738356260913) (lf 1112467182681440268) (lf 35738356260913) (lf 35738356260913)) (node (lf 16175128805) (lf 7231970430594467725324) (lf 16175128805) (lf 16175128805))) (node (node (lf 96216999387271) (lf 3162479) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906349229) (lf 1080959577745129518) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453641) (lf 882790197346467866) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 7231970438291049119770) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 1080949679992864796) (lf 1466515) (lf 1466515)) (node (lf 114363102445710) (lf 936852088599216188) (lf 114363102445710) (lf 114363102445710)) (node (lf 2023639) (lf 8707800059272789360708) (lf 2023639) (lf 2023639))) (node (node (lf 2214846491) (lf 878307491996762156) (lf 2214846491) (lf 2214846491)) (node (lf 33539064504349) (lf 837768493180338228) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980222109) (lf 5903651732698609958920) (lf 16980222109) (lf 16980222109)) (lf 3326211))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 10920724719606218145800) (lf 1135032463510175844) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557171377) (lf 891789696731340812) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 6493947546356924235790) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059465) (lf 3424633) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524477583) (lf 109960827437128) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646789) (lf 846764698862321696) (lf 1646789) (lf 1646789)) (node (lf 16174948529) (lf 7231916398394055458848) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 900827138327379996) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 1134993975838244894) (lf 1564857) (lf 1564857)) (node (lf 1080978823225868432) (lf 936856482619195460) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114816747)) (node (node (lf 855771900802187414) (lf 107214061436974) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 95509714830349899516968988) (lf 9298239987019668127816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6107619359) (lf 7231916385199915925512) (lf 6107619359) (lf 6107619359)) (lf 3162383))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879653513) (lf 83572548173848) (lf 11879653513) (lf 11879653513)) (node (lf 1614019) (lf 806229005224329230) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 7305703364793423233038) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7674638247921714299016) (lf 3539327) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124826914795126824) (lf 9371846792941266337816) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1925325) (lf 1062937480976498720) (lf 1925325) (lf 1925325)) (node (lf 2023651) (lf 891800694532128800) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 954870333990141982) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 837761897721184296) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 108863664537670) (lf 16443416773) (lf 16443416773)) (lf 16980598973)) (node (node (lf 10625756967207516225564) (lf 1144021519816441908) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 1112473779482869768) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772475619) (lf 891787500392595464) (lf 15772475619) (lf 15772475619)) (lf 3244315)))) (node (node (node (node (lf 872488965) (lf 3244337) (lf 872488965) (lf 872488965)) (node (lf 15369347241) (lf 963880284506996808) (lf 15369347241) (lf 15369347241)) (node (lf 8523341855) (lf 936823494652878856) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079493) (lf 6936696424625011425292) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417357) (lf 1026907586123563038) (lf 1417357) (lf 1417357)) (node (lf 98530627489893313900199942) (lf 720660606197432346) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 6936696432321592819738) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10182981046451145162756) (lf 13087408224) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 8855301943827497320616) (lf 837755300651417628) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 663631) (lf 1062947930162167856) (lf 663631) (lf 663631)) (node (lf 16980549861) (lf 7674728343549600366652) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223397517) (lf 107213658783784) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107355) (lf 8855337969871575646252) (lf 12685107355) (lf 12685107355)) (node (lf 1007707) (lf 7674476113383164837896) (lf 1007707) (lf 1007707)) (lf 17114734785))) (node (node (node (lf 4764803079) (lf 3195197) (lf 4764803079) (lf 4764803079)) (node (lf 6912598055) (lf 1144031966183538774) (lf 6912598055) (lf 6912598055)) (node (lf 35737953509409) (lf 806232303625043980) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175128745) (lf 846753703142064140) (lf 16175128745) (lf 16175128745))) (node (node (lf 96217938911367) (lf 3342703) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 98965710962740) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 936847139119169562) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856716849) (lf 846761399723458586) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429708439) (lf 900827138058944536) (lf 14429708439) (lf 14429708439)) (node (lf 16443187381) (lf 756691606870229022) (lf 16443187381) (lf 16443187381)) (node (lf 1513262256791076936) (lf 1062952878165819452) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056315) (lf 936857581526843462) (lf 2056315) (lf 2056315))) (node (node (lf 4228128799) (lf 1026927928967725100) (lf 4228128799) (lf 4228128799)) (node (lf 68723570860061) (lf 1135006070466150452) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553096503452) (lf 7305604282303086018568) (lf 138553096503452) (lf 138553096503452)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1384615) (lf 1144040762276560998) (lf 1384615) (lf 1384615)) (node (lf 12953559217) (lf 936825693676134412) (lf 12953559217) (lf 12953559217)) (node (lf 7449960547) (lf 7674539167076483022862) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 855780697969049742) (lf 1080981567977685078) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399305) (lf 882793495881351200) (lf 14027399305) (lf 14027399305)) (node (lf 1007715) (lf 792721502729797664) (lf 1007715) (lf 1007715))) (node (node (lf 12416393353) (lf 1026927927893983260) (lf 12416393353) (lf 12416393353)) (node (lf 1564851) (lf 6420241649148895789096) (lf 1564851) (lf 1564851)) (node (lf 14295916691) (lf 1062957272185798724) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 1318945) (lf 1135014320159031342) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 98416626425882) (lf 139101174472891) (lf 139101174472891)) (node (lf 12913153246644708950046) (lf 792708308590264328) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3293455))) (node (node (node (lf 6198790635083801870468) (lf 3260753) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772115119) (lf 774704907478728732) (lf 15772115119) (lf 15772115119)) (node (lf 1613893) (lf 720654013691068430) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 7231970431693979353102) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1204243) (lf 83572547936280) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 9371657643955939688476) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794243) (lf 87968917078048) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 7231970450385677025328) (lf 2056403) (lf 2056403))) (node (node (lf 837756402579759250) (lf 1035935127282958366) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 864783493874843688) (lf 8120705081) (lf 8120705081)) (node (lf 12618104419007622332438) (lf 1062963873282097232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072813)) (node (node (lf 106113677910173) (lf 107214866743354) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 1112477078017802248) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918533) (lf 5682236762817187397644) (lf 64328745918533) (lf 64328745918533)) (lf 3211553))))))
set_option maxRecDepth 524288 in
private def p48325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c64588680a1df145c0d590ed80560282875c56721cd438e259802721c61502874c01f21d11f2642187c8a1d3438c8704f9b8a1e3e6a873c57902861642872c1a31f39438e43d90bb0125438625b85409167023404987d30f96224447088b30fae1a1c33f8f690516195c86fc2bd050502260ad8277010f021c0078088a1bb11dc2878573006a124286dc03f2049436626e8596a1af149479250d5805a09c41164f7186a61bac7b88830a1a709bc1b850d1839e0dc2867c5a70e11412e292904aa19b138c04050cb84f20dc241bc353109e20da864c1430b311fd647187f4a18f00c411750c58cd20a22861c37100aa0b6c06450c18caa194c2f98634a17f082c3d64fdb88ee143c26d802f1fb542f63e090bb91c61f3285cc47b0a0942de2b38598a16b11dc01a8492a167052c0354f57866a3d5a858c015018542be7c382f8a15b0b741b850a5884a42940ed50ab871e42440b043a9866a10ac1d450a98ebe0f52853c335075142961ad846aa1471fcc08f88e10fc5428621e82f8a13f19ac384427d84fa1412847c525211d42760ad8214a1370a7c14348a791b2229a411c843104542662ae870895eb027457a5097813a2a82464c8c90dd5425608c81f2915f12c432a47e5915e238c43d407391c61f92038c073000201c2849c4dd0aa942461b3846aa11f412c284851b1f971b447e5508d91a21f9a845c02500523902844c8d71129222646c8888a10f11f43348504a10b19ac84050838096035c06150818cd21c2283fc6d10a9941f60f9907b8fe623843fe50798096032c0625077809600ac0658082a0eb069c839c5ab0b7d41c644188039086200a837c43d03ed41b622a87aca0d70e1c235506988ee00bc26c8492a0cf0af40d980c8a097147c82550658a12153a831c0e71f2d4186073850d035600c4050505f8a3e14b4748505d89c2155282dc50d20b300c445d505788fa1c2282ac29f0505414e1ca8288a09b067c82680a0907f238c41f5051871e11aa827c4550429413627a8180a09714ac79f504980220612823c5090aa541162848fcaa0870a7c7cb5041806240f23eac8430fa93f8e2b985ba89d713ac2738fe291770a7c05348019176200281fc14b03e540f614f8228a077031c064804b01f940e602580cb018540de23b851300663f6a81ac04b01a6030a819c517019a40c60d580a0a05f007c04a502d90422202815c1ad042d40a62ba8592a04f0ce41175025803e01b2811c39f030540861038598a03f063480281031fb11fe645d87f88efb00bc04247718ee21df4384501d82ba165a80dc29d04594066809809488ab11542338370a02f13cc80ac3370035404e7ae8682a023092c17e500f8ebe1a0a806c1330b25402e7ca87ac904322444104fd5804e3f52804c011200f14640534f858a2a3e12802c08b004a065c0495003839607341b84f4784723d1a800c02501323d743404fff912222ca7fec513014d3fee199838b06853fe60358ff78fae23843df487790ee13ba7facfdd10f53fce0138ff1812a3fbe29f8fed8faa210c4414feb812a1f3c03687c391a21f0a7f4c7d90733238c4574165865a05941cc4fe7865a0e62477c8f111dd3f962d081c102d53f8e081816a9fc33f4c04a4fdf8fb23f7647188529fb715cc2484fd982d63f5e7b087ca9fab024c2428fd38faa210c42d4fd190c223443ed4fcf8e5e3d1a426c84d109e23b2414c8d9105120e647888389f9b18243844fcb89ba15327e4c15b01013f1e0ad82109edb15bc38441d98e560de40ec482d84a20d4c7b6880a8f771eec416488591d222127e2ce231c4212cc7124fc386660fc41c3872306853ef61c1872b1f793f067dd82569023230c4084fbf9092235e46c88d69f7b095c39d8fbb9022230c46d4fb986660e1c1a141d98e760cec41388d483ab07541b381d89f6f07d43e688e30ffd3ed63dd884c918f0ff42dc48a9918622a23dec7bd118e1baa413c8e9104d20be3de882f06a53ece424880f91b2203a451c8f11145230646188c09f63138c7d7c15b01091fc62598c188f731ee43f84fad866a1ccc3ac87089f471cbc2f58fa29f5710547d4c745072f0cb41cb4fa7914623c4405488791e2221a7d2cd9f1b3612cc6ce4fa3893618ba7d0c66705053e7e42b87e991761fa27cec5ab03012c1e5838b69076e2dca7cdc1ab1f3300cc0504f9780623d6a7cac46508a60dc27c9c2b90a3200c405148b191623e4646888549eab00cc7aa4f8f88f212aa7c6c0330a26028a7c5c2ab01453e2617b8f878f9a238c40e4f59818603140418081027e10bc1c88f588f6b02543e787b510aa121a7c2c6670a093e0e36785529f031e143844f7f885e0dc27bec2c71eed3dee1538694812b022c04a4f7581d23dd27bcc6c70d253dde04680ae9eeb0a647ad4f7385aa03127b8c8e911912176470885c9edf1af43404f6d91e220ba7b5c26901053da602280ae9ecf09c40414f658f963d8e47087d69ec323843f94f5f8fea238c3ec4f5d916622443e94f5b8a1a028a2abc4f709fa153a2aac55509e2155a38bc7170ecd225e44c88969eb31cd412183709eaf10b43ac83a89eab144c2494f53882207ac2234f518e663d3e12286349e9b161c09b85989e9717ac301427586ea0cac1e0833a84c709d413183709e930dd41d684409e8f17ac3164f45843a006a39cc72b0e71) (q (ReplayFast.packedGroup 6 0x3ffc7ea80c90d06233415e871505ee3cb412686b10d6617ac3178741114a3d664468766847706246f281a31d7634d469c8fd5004a02643e98821011600fc3e5810308e21ebc11d8f589fab19647964f59804a02643e98fff0faa022c34188cd10ee1c542f787430b463d3610c886c847708ec11a82f69e933d840d18ebb0206062444c4f478312009447380990f963d840d18ebb05c2098427581b311d223c62968e8291d3146c06c80c300ae435a473cf2b05220984471c52b1e59238600f90f691b3012c7ac48d181163f52467c08f203d233604590008f6b009c3da48cb8e6e3d32464c0250621230e28e90e8916f147487041d98e26076244fc295224122660478fe490df1cbc7a3462f8e5e18ba316c72f0c5912162378484891311bc244448b88de122a243c46f090d0e6e196839a8e7b1cac39e473b8e561cea2bfc7310afd1e563968794894711c42514171811e05c20b4c08f02d105be047816e82db023c0b6449d88e21272250c471094105ae047816a81630234058433b86560cea059c08d016502b604680ac893f11c424f484f881a3d22049c08b0125025e04580968133022c04c483d909e20f240cc84f1031204e427881290872364437480791b2201a3dbc8430f6d1fee42187fa8fc3210c3f0483391c620ca006c8e3001921a644c88688433230c10c489d9186227a448c8e911911ec647487b0911b23a4473487591d222723f6c8f10fd92056478881490832244420412f91a204ba3d9c8d10f65218646888609013238440447af91c21eba439c8e1116d21c6470888c8dd7233c375486f91961baa436c8cd0dd513be43984ee906b21c4277483390de13ba418c87509dd202643684ee86a720d41a9480790660d4a402c83106a5086640482188fdb201410c47b1900e0862097c7ed025d00363d8800c8f6f1edc00647b38f6600323d7c7af00193da6294808d1ed144a60178492895f11e425744a788f2129a3ccc7330f31159623d8564892311dc2484111866e04421a1c33306853d3e39a8f4e8c6b1cd431a42758e3a09d2256c479095912a623c84a88bf311f42fc448f88ee123a24bc477092d125623b8494892711dc24945878e6e161a312c4770c49420e2999082a24b0a847d04f5588ee3d52890c0d905aa071c06390cf89fa0a0a130cf0304c243fc71d42d78ace16ea130c2d71e4a3c0c1308fd981b212ae02b85351ee50c46045819102063f6404c426185ae3c947818d3b1a6e3a0c1888189095606441308eba9fc70a541414853899e0202255cf0305ae3c9474184ab219d1f5e7ee87c089570c440c48de522323c7c2d5801f0072022c25580950f9623843eb80ad0366060c7ce8011021e09ac4298855852a08b2429cd3b1a6e183430d8fe2895716ac6f2801f0072062404584791a7634dc1458855096209ac8908011001e3e740c281b303920e9c05687990fb2238c4299125045644a42df85bd09e215d42b784ab0c621c22894cfc3224f1b4c3d5512588de11e42fd860d0c36122c38485670b021592890c28b1a7634dc11682290c1a186c1a1815d0b3215bc88e87090cd60a1a42ac46f1bca007c01c8189011621540088f9d036602b43ec87d711c6238442987bf2216121242ac28b1bca007c01c808b2242215442988d111c61f6c3e080ad00d601b40d9814304960844116912384521c9c7dc512188de121c2fd911f84d608b288cc5ab062d189601a850f0aee189424b50cf9d063c0c16b8f2522260c423f9c5a9219d1f9e12585fb04590c463e687f3062109ce016801a84c303ac267815b010e083c1398261039207141b843118116379401c801f01261f2c3e788e111a21f5c3f380ad0366446475d8f9d002203fc1888f9d021e03fc00885ab0306007c135911d223e08440a1811d06720a54114511f861e0c6c589511d9a7634dc1458229045a1c9c3068fe3874e1c2218bc50f1fc50c460d98a89041e084c0a183170622047419c8228a233022c6f28039003e024c3e588e10fae070405647f381d6133c04447cd804a068c75d81030116024c3e588e10fe63f9216bcf0321fe38ec3e682d71d05118e27884fb0b750b5e06c8d3b1a6e446423486d3042e084c0e681cb04c6057419282d72005114606c81c71f3a084c00a810b08a2118c060911b85ae0dc245ec8911179446606c81a32219445e14a822aa22b050c2c9510985164422889c1911d75444630586190e11443e28784770ae6125a886c29522130b54140828309fa19ac1d480c69167135c86e47cd9e063cac8838f0308d2011404684711a6a34e46f2801f1166442478f84b50da602bc13588e30f9a214c04a848505160c7c15e8f690fae23843df910b822e01aa884c8b30312126469d850f09ae15cc2dd858f0b4e3d32459cde5003e023469a8d3901261f3447188b31e3e12d405748b39bca007c781846908ee143c26b85730da6123c3d685fb0ebe22ca883c0eb09c60222057c045011a11c43e087d910be01ac03680ad015e127c094841b046e43da882c755050d440e04687c10fb201ac05681430366083a87ec04d21f94406313864ea1ff039428b81ab05320292874c08b21d143be06f90eea1fb013c1b850fb81ca40c628b9030a1f3196435950f7a04a01ac1c0882ca1eb1d7c2fd8686902f0d4c41988d9102e0b3a879c75f0b3616e27d3cfa704a1) (ReplayFast.packedGroup 6 0x40928ebc15d042d47561458094a3a7071c06451d18b5a1c228e1ce3b1bca135c8e18f1ea39f00fc00f87cb0f9e21743e18f910942436c2438485239b17ac11c862d0e36472e45288750c05471e28a868f21731e143b987f321721c228e1cf25007e007c69d8d3702b21f348bd8f251e5a149c25891970b563aec28a8471032223442b3877f0b85465e28a85bf0b761e143b985670ade121438488510cc621742fc8627094145ee28a86130c121fcc2df85bb0ee63db28abc19122ad45e62948de5007e007c473917b0fb21f6c885cfdd0f86442c242510f806a40d6311910e8f9b05648cb87cd0a3200ac06f9001854e028a3e6d0010f9a3a0a800ce3b22f240d48cb80d32002435a81ad1971e4a471c74180d323863c7c71d802722f2062404c87cf1f22056c0ac86671a6e34ec8e5808704ca09e4801903509e242dc24585fb0d8a46ea8e5c4e3232d46261508271231147262bc8596a38f45e40c48e3b23863c7c01380990f963d8c2948045015a07040d18ebaa38b14448e251538366454a8e1c159232e14448e191c58c2a44a28e1c4d9232d47067b28f68a2eb199c14d9174a37f42ec04c51bd8a2a46ee3bf868ea32f06ac8cb51b98e520d0a8cbc1590542465a8dbc511236b185485a51b38d8a1a3a8d8c7cb0131465e8cb8de4a1c343843d65197a32e38ea8d7c0c503fa03228cbc1590cce45e40c4801f232e02628d6c42d0eb21e628d5c5150d253f363098fcca353180c44e886ca34f13c427e8692a34b22a41a951a38d8a1a4a8d0c0c300a60dc28bcc1ab22f1467e3648694a29f14bc8a7519d8206466e3ec87f5113146663fc84ee8faf1f5c24251799c7645e478f8027051606240ac80930cce465e3e582871ec20e540c481a31d763f560818fd4a32b0b5489251938b4221dc3fd816aa2f3056414580350c46199c8bc8231045a46461c483428f9b38ec0c487cca31f216c3ea8092a31b1f2c049518b893e121442e8850a31300b48c3c6170459461636491838c2e1a4a8c0c58b095945fe15e9124a2fb10a4853517b9bca13a413051798a22187c34b8721092d45de85d8092a2eb144436486150d2545ce35c87aaa2e309bc1c9516f8eb60ea209ec371027204f400d516d9ec602b28b5c7f90fba02b28b4c75f0d09459e12582f6a1d317f48745165857a3dda8b1c05100354586088801aa2bf162c254415982b238ec8aec51722b706ac82c51598fae121a8abc10302d5455625a8484a2a300c48a85153857a03028a8c29f013d3e662898f98a29f00e47be514d82b6138c2cc514b8af2163a8a4c8911149451e29a8057057a03228a2c2bd1fc5070e0e18836919307044645141917a1ac289ec10302dd444e26d808691c700b44714f498c4e1e3435648e384d201fa130cde50477007c049415991c63cac8a0913d22823d2413086b9047634dc69d846902b211a469b8d3b1bca007c8178093051609ac18f842f05a2444c0e29143a0da43863b790e0a2833d24130823b1e563cb435c8d371a761af4781846922823a0c06c81cd0396098c16a8324a2831f2c7b181b31a6e34ec8a0815981d609dc10b83250266056421782d106e145066f2911d807202b27a4c26104763cac7a4911ca27f0a44817513d9e0644ce1489120a23b3cb435e8f0308d2084c0758de5003e40bc049826b03223aec7ce85ab03060044087911c9e9309847958f49047644cc130513b82b6083a89cc039226f070405651339e061f2c7b186b908d2084c06c80eb1d06379401c80ad03823aec2d58183074e0e94870c7990f55239e01c8f7684c3239c8708e8304c240060e390011d750986473912121c23a0c13088e704763cac8998f2ca26b12d486e8f1ea2671f4c7ff87d50116077c32c86830d021d7c38a9135057a44cc7ce85ab002a16fc27880c8a26b22f441082f905ee1acc209837b0e82110c426c84d0ecd44ce75d82bd0b4221dc2388f25226314d402b80c8a25f02c4896c2c71e5944ae85d9120a1c33cac47382611e5a4384890c0250129442604a80011eed43de1388084a1d308641a950e18f963d8c3e988bd0116196416388e91eee02c42ec80091011407e1638f689e8f070444c8007015923a632c82c70d6508ee795823b1e8e3d2447448f1899a3e3a474c1a31e0623c475d80d911d244248004f4784763cac7a38f498d7a3cb27a3cf0303123cac012823b1e8e02643e58f6103463aec0818f491d060364800901ea1af14d402b80c2a03f0b5406384fd05120e547eac5a102dd3d260c48f2b004a08ec7a48f478d720a2c1488f0308d209ac18f8327057a0b540758e8301263794274c0390f963d8c7bb423b83463aec012818911ce02643e58f610476146c27581b309d240d447844e99e56062401288e701321f4c7ff823b09d21a0c46687150f963d840d18ebb0206139c0b7874509d6105c0d98f471e06423c28d87cf211a208469a8d391bca14b4741805701920af417c82f706f609341cb883b1052201c19d8147023908ee0c48f2b004a239c04c87cb03463aec045823b1faa3a0c80090350a6a3cb479285a10cb211c44044fd5831200944738f4981321f2c7b081a31d76040c44c427380a211e4139423b9e8e3c0c0c48f2b004a239c04c87cb03463aec6f28f491d0608ec7ea900183663f962d088c89fab3c9402b8535004a02643e988bd1042))) (q (q (ReplayFast.packedGroup 6 0x49fe14c80faa47b00e491e527d804200e485987c10f7e1fd47b1923ca4f706d488e52798ae6130424852778c3a08ba93ac299014d49c60708f8aa4db00cc289857309ae124292fc52b0d613dbe32c8f6ea197012c92f426584ca432a932c15f02ae0dc2924c4e300960204041815f02ae0994856837103a20302912c1b7119d446e29588089c77030c88d80c4837f492478f926524da38ec9128e83037e009c016804b04e202140a1815702be49c2939c481142149c60df82710b5605647728e3b200a1f3c8468197005a4894741804b1a6e34ec938926f003608bc27c84f30a020d0c85685750e46032414481750b8149c60df802d244a3a0c0258d371a76183430d9271003611ec2808709215a0e9c1445271821e1c241d3866b215a0a22937c0ff045e0ce408e526da4923c7c0ac8ee51d7638ec0c6802724d7024c3e58f6124d3040c9295267a15a0322932c4e3037d42b616d90aca23710bc88d5261805a012c06a8f6aa4bf03547b952499fb606fa911c7c1217608ea412c6b90ca50d4e44e8352837f38ec0ac8ee5032e06fa130c24b0ca906fe71d808b244a3a0c6f2922304c23c9402b8535095215e423c90dd1e3e11bc00f80930faa1f2c4388f2d24b23aec2d592491bca488c86e8f1f1e5a14ac71d801f02b23b9404987cf1f2242343e187cb08de022c69a8d390cb220242ce859f037e159c24585fd0bfe052c08f81250f7a001c412806906ee0cea0dfce3b244a3a0c6f2922304c23c9402b8535095206fc86e8f1f003e056477280930f9e42343e18585029649840348007023e120492f859924c709bc0b0526182b23b946f2814b244638ec0df90dd1e3e022c00f80930f963cb4295846f0cb220242cf859d0f9e423469a8d390496497c24085fd0bfe04943de8377104a0cea92fc1591bca488c1308f25244a3a0c02b8f2d0cb238ec29a84a9003e024c3e98fff1f1e18c42c0858524be16640b0838b0caa08ac35c828b0d01497e0ac8d371a76186c31b87090b3205841c7925d8ede1eb292dc1750b75496629581591dca06dc2d088770bca19643c68f2b0d8a1dfc3d15257836e168446741bf9bca488c0df5255907a1baa89ac35703ad06fe71d81591dca065c71d90dd1e3e11bc00f81591dca34d469c88d101261f3c3e887c3211a3e4440084870e3644d4003803b807600f40a5811d00e20ddc19d8825105620bc40881bf04a210e40f95253836e49462d0816aa26b05648598ee484c344d4130524f8ebe16e2130ce3b02b23b940cb803f04c1486e0cb921aa49b1494250524b8c6a193291cc3a5030d43460e890d0a44748e491152499f0a3caa923c4791f0949168fb8504a47337940ac8ee51c76065c71d803f0962098290dd21b012548b611c8fa710dd41ee83d81f4a457489c0fa88010fb9489671d81591dca065c71d922b244a48b40ac8ee5247206f429680390082010c00380271a6a34e404987cb0f9e1f447b1908d100202c425d88651e5a0b2c417814d03e60dd408e5243805a0204042826901f148b691c80391bca0564772819702b23b9401681bd0a5a009c04987cb0f9e3d8c7c882710162121c79685fb2459490602d8370a47305647729239200948fe3e58f63244f14b4913523d836a13ae27580aca477040c08f52259e3e38ec0ac8ee5200a489491cc7cb1ec605647728f2d0a5e489a912c039244948de90e87d8a46b01142949226a467011429481b5031a48c60568f65012548be3138650a45b0b1c42a8f02a45738ec022852902b23b9480292298f963d8c913c1bd015948967ed8de4a44713347925221807201aa90fd1fb0125487685d900484c30564772805f003e098490dc7cf0f8642ca90ac283050e09047c0c42905bd1f3628c921482b305643e68f812433146415c92178062029a90ac2a7014d47fe28c80e5056602927c0cf8102b647fa909c11f0126482e3f487d0a40f18cc25651ff9f02481c3e68d371a76482c74180d3010e09e413291fea4233cb41639200a4173e04138920aa41f1dcc38491f723cd48363bf85bea41738ec0ac8f81240e00b430b91b722fe021478f8051004e08b4792828b241347e47b4520789c63e02902c02d2199480e1688282a40314b40e080b0a3ff400c10748e382b6238a8fec09523f73f4c24351f98fb242ec04a51f78cca47963318708a3bf040c0c88898a38708a41168621068545e62d58f849f0338ec6f291c31f0245e28cbc7d510ed3e063e681591a6e34ec28a919708f214d402b8f8f095218c42c08f810fe61e142ba85c29f03145428285bf0cca3e028dac7f30e121994282519782b2007c3e68d371a763c9401f91b523ca3c7c30b8f2d0a4e47dc8cb84ff0b56477a8fbc527007e1f340ac8d371a7613ec8cb51f58bf6121a8f9c5670b0215928f8c5af074e06128f7c24b00d947ae14d8692a3d318c432551378a5a44da8bcd17902b214547418de51c761f3469b8d3b0c2e45fc8f5856f0aea47b43ec90bb205e0a2c33386970ee647a28f6c52d11cd47ae30b85150b76170c28185a90b4e1e148f4c70923cf18c42fc51799c763a0c8e18de502b23c948da8f2502b245fc88791791e3d46d628a84b5236a3c7a8f2d1b702b1478e364861723c309ac32a51c3899a470a8efc667054244947c2828705ba16a485351dd854208b28edc5a90b56429a8ecd02f217a) (ReplayFast.packedGroup 6 0x15040149324a19b1c4c8665375907223929b9c4e30b2d4dc62678f8ea6df009c7f08484a6db14742a0536b807201b29b4c503050d4d9e0ca80968f6b11bc3da536589fe0d8c02e9014a5630be4847882125614d8e2e6853ea6c3087c143535f820648029aec103032648029adcf631ed148068cd9200a6b332647b48d70a6af43f404244a58b0e12942cc53558cb2148440453538d82150a9a8c03922db45b43e5534f85221af4341534d88c208429a5c7cf1f2212149a4c5670b79205640a880aa68f011425045c3a65e40ba2dec5bd09ea170a9a2c50d01a202829a1c18d0522025a9a0c75526054cfe04080830482499299ec5330a9d0abe0d782af01494cee3ea88bea027404c04c533988ba0c8a99bc045093d4cd615393338cce0a1a998cfed0a854cbe00f803911ce02b4812806b0836049c171823711c14cb63e987df012a0004056532b89ee4ca61cf8286a64f00fc24f53259fea1212991c027012548f60a5818b0206047c3f18f631ec248f27d9c37b1f654c861cf8184a63f204443646998e1e1ce2348c69109ee1a627d9c2571f66111a7bfc12703d2054a3a9c7010dea09147bf47518ea21d4c282531d840202e40ed531b883a1e5298cc1bb028a07d298bc4b30a7d4c5623b850f0a094c4e28b81ab0b754c4623784b90f694c3e3a58fe6a61b015c29a80c4a617104c22153098822110a983c50722514c161fe8ffaa60705d41d4530188224bfe1bf873b25fb3efc22152fb8d8222da97cc5230a824afc7bb52f78d8e4bd6285854ca53302340e085a1253202b2979c0e501494b9e3e790bb1f224b9c24352f1806a187488f510d913e4432959d2b3116d4bbe14a85030b5616a4141828705a6429a976c4330f314bae2dd85c30b361d7c974c809115a1a0a7c5c0311f154b9e01f87c110be01ac03684a1245b0e04916482b902220aa96dc25125b6180a228c1a308a14b7e36492dea5cb140c34952e383464b862d585baa5bf11a496ec77f0f594b6e43a880ca5b3140c2dd52d78cf2121a96ac02121654b4e2b7857523ed4b3636480330566185496652d1a57214fa967c1ab23fd4b3605384970b6a1a62965c15d02aa0dc2964c75f0b7d4b1e8b687bea3cb1a64349875123c94b163d987cea5871dfc2df85030d1d4b068b68878a57f1f8444152bd901221e295dc1b501594ae63e48882a56f00fc90dc01f24354ad63bf85b8a567218443e52b191021502957c01f255b1a04955cf5d01294aa67f68094a327040c8c952a785ee02c4952cf6310354a8e29692a1837a02c294fc851253b3d8c75d529b802a0212813c5fb204d06fe28b9058807706fc28b803aa5331f8443b52979fbe121a01dc1bf00764a560c49058a28345044185293836607ca924c755214d484626b85fb1ea9471612583209e571f240364f2589ee0a0a78fcfdd090d3c0e7ff88309dcb20dc46f4ebb808a14a40564d3b8b0a12a269bc4e3010d056626d91c4807706fc69b8d3b007600ac78f84b102b2012c06580830102055c1328e8309e205640df803b1a7634dc025802b1e3e12c406580830102055c1328e831e56492475d4e83a07210bc83c4159837e145c0ac48bb86ae429a0acce831e4a3c0c0ac8ebb007606fc01588ba82b3056477292690ff21f749085289858e02c293ec47d003544b6280909a9e5b13f41434f25837e44bc01d4f1f837e00ec0158d371e5a3c948968f1f019649c626788d98a6a01447c788d9095144b628b81be9e3f3a0c78f912ca25f00ac9384f1f837e00ec01581591dca069c2d580a101c23c0c29681bd225e22cc78f802924f93df62978f7ca25b3a0c01d8f2d1e4a06fc0ac8ee51d7606d426781d524d21fe43ee8a9901c248048968f029e5b06fc01d802b1e5a4a2474180cb2523145c0d380a0a51306fc28b81bf008a3cb44598f1f0052056477281a70b56489c93ec7d91fba4a22866c3790e753cb675d927d1d0606fc28b90cd1e5706fc01d80cb0056028c04788b31e3e11bc0ac8ee50a363cb493485a10ff213bc0df86591e55433601d927d1d0606fc81c80cb009600ac948813321994a460df903920f210bc065804b005634dc69d84e304ca020a946c0cb009600ac866527d9d76056477281b50a52011405687d924b31fd49344de5834e16ac69c8504807706fc018803a9a6b34d408f4d398b7e16ec39087510e1134d6003806a807706fc28b803b1d7622ee0d388bb037d00ee081808f24fa4a3402b853502b23b944598f1f08de3cb493487f71ec21fd43fd87c3211a1ff4447803b096212a42bc9258807722cc78f802902b23b946f2814b023e15ac69a8d39007601aa946d28d1e494a3e3dd833aa51b056477288b31e3e379425a803f005242cc3e08fdd0fea06fc28b92691d76069c2d592898b764a1e2b38484a4fb37949438011001e3a0c2968e8324fa3c940df851700720564772814b11663c7c0148d371a764a2475d81a70b563e740c281b3085644743ed87c300d612c42dd85bf03b615bc2ba87550b0a1c2431884aca4fb00e40ac8ee511663c7c01481bf0a5212d493e90b31d761efc0d38f631f3a06cc88e5287837e145c943528b8d721952943cde51d0614b494492871d754a260ac8ee5020606d48cd911ca50f06fc0ac81a7014249fc0534f2b854e3caa942c88d0ec94a0e307861f0e114a0635888bd0fbd)) (q (ReplayFast.packedGroup 6 0x102c2de839f067a159c762900304220644081814324250c463688f371e761484369809f1c8a3c3400f86b91aba358404a87d30f9642ec45e8f6310f6453c9e485431d1a12c429a80571f1e12a431386330c6216142c085e71dde115418882bd0d6a1e343d3877b29010c4602b8535019206cc0e38ec50b420c42a48c09f03223912811c5ab0352408a832c0db20c9522604987cb1ec2040c0b4547b86e242b41ce8280a693015c00d5259867a09bc114516781b64cf204fcf3b0da649648b3805f0da203ec77793491d8a3a34786914f058e1f7c410947b0062069c04f5167a6923b140cf9167006252228c0d14f058e522a8b3d2591d1a1b4c7869167229e3cea8b3d16724b23a34a488f36a2cf49647468f370a464d24762819f00721b4c78686b91aba358425884b71e66524c8c081b3015a1f7c41085170b7e16ec390856f1e760b1c3b787090c6200c430680a70ca20a2c8b35493a69216ac76251819e6e12dc79984b126923b140cf8d5d1ac206040c18015021e145c2df85bb0ef61d543d08709042218c48c054918a461ae49c9cf6327254d2692c8e8d26923c84a47c193291b467489cc52d2271522e95282f6a90f0a8c05253d580624f529a4c1af24b23a343c194871dde00849a4923ca90f1e0c92c8e8d290e06bc28b84610b7e166c0e0911d0fb21fd40818171072a0a8c9d854898a1a039c05054878a5e3cea821c0d120854f5615a80a6a4b3520c92c80b90366145c0668eef0da63c3482c8189013a06bc0d38f211d8a10f40a5810303e61ffc3fa8169072a0a0292cc5172906033477780d100621b4c78693d5014e06240d781a71e423b1421e814b290e07e492c87fea90f179c79b53d5819a3bbc0688f37013a0ad49ea85e71dde1b4c7868f21087a2bec59287a10b7e16ac0db8ec4a90b052c21e81f8a907145c9df45458bce1512a40c76f0e11515601f84b728a951fe29a805721ae12a40d985790bbd5156a2a88b6a8fb179c777547b8da63c3435c947985160ad48508f20a8ef487443d5475a8ea035c79b80d301963bbc2f38e45200a42ec43d86b9287d51d602b85351aba358498690d7085e133c2548f8f0b0a09141b8926504f2021aa31d4631eed51ce0288082a8e30e94140546f8226003295ed2bd0a793c9614c8f24a8db00ac0258082837301040dc80aca8d7084c01c814303664b1e963806aa8d300e400f854110f621e443e90bb1ec61f0c11d80ad00d60624a33c1b302860842a32c00f0459518e3ef88bd0d6551862939412a8bf00b442a545d8a5e3ddaa2dc531099651660288f8ea8af148c01c854128ab4ae40365453896e22dc95c90daa8a300ac7ad544f858e51367c48096a0571174815544b8a2e069c87641c5821607140c05449853a0a0aa23c25d0451511615b86672651510e15b869707ca08aaa20c5fb045550fe28f8542a87b147c2a052e589ea4b9224ac02f092950ee1968417106d50e611c94378bd618baa1ac5210d76150aa19c39f0509439e3e787c30f96217401f852700d6439c24f54318a161e2c0d686970b7e4e36310938ca13b03b484e542f85420a1a85ac507216950b62908540a353196433091a89e4b033c16a8f250146003c86780c49e4b0b54792542b86821c22a14c51905760292a13c43d05f9509628680e91f15508e3f28680a67f008c25c84849d0741e4741933ea843009c242541f89ae50762b993baa837141c25f848ea83317ac32e91491f9d505e284854c8d13145428186890b81505629884c70a9d504e01f84a0a8230a4404a540f8fe616e216bc18905ad50362848fcaa817030c10a805300aa1152a04c6d10aa9501e30b8690a80b141c25f8490a80703c42aa5401895e18f425453ff9fae024a22bc45704ce0c9a9fec51525694fee26190b4a40f016c903524180b249029fcc51309214fde01280931fda4db2970c1a725c1498e03c9262a7eb3d1c3e553f38a62161a9f8c57922294fbe35c938ea7db06740cb8ee6a7d706547a344978066125a9f4c0390a464b46968806aa7cf232c2c753e5807e12d403553e38a4e127a9f0c25127bf3eec39d53dd85164aa29edd0bb23a94f6618282829fdf3fbc04953d78072148c88e8ff7274d4f5679081991ddd2c9e0c693229647015c29a84a896432c845918481164d4f4e43a88d4a7a312e429f53cf801e08ba9e6c6d50ca94f2e2668654a793148435f8540a78f06d40b453c58a524cda540ca6b1502046454253c38a4614fa9e0c19d01254efe01893bd853e028a9ddc50f091d4ee628b81ab01494ede388873aa76b145c0d780a6a76700e4963806ca70b040c012938502dd4e5e19a8333272d4ec60d68406a75f161c2c753ada2b201aa9d5c13303b920660119159274d04d640c88aa826304d4098801aa753130486e53a78972008c03553a5804e02529d1c5231eed4e8628f938ea73f148c7fcc0391ff23dda9cec039007e32329cdc1ad27331e0c2de5397835a1184202c78308094e567a3939390f215027a3cf611ec614b47a353918ff221fa9c7d0bb10f615029c6c6090fe54e2e01c80451b39487e013921ea71304ec00d5387805a08ba9c2c7f90fa202629c1c7f30ef615d42de53818ef61c942de4fb3881e0b9c11b8fb2a6ff15d43f9409b813600b407b537d8a4602c2059c0450a5202ca9bdc5230a814de60148484a6ef) (ReplayFast.packedGroup 6 0x12c486e4f5b89ca44cc63747e39f9202a414182bd050e3ddc7b48429006e35d49b88f8e8f67148c237808d06620cbc01c84b9004615043db888289cb13940108029185e3f6c6b144e589ca36142918331065a1ecc0c487e3034e06ac6638cfb036a45ac0b447e38f661f8c3ff8039185e00ac0c48f5b1a4a13946c28fc9276a069c0d58d45198e33ec21e81b50bce07da3f1c7b303120cc419687f5034e06ac66393c719f51ece7e487b3007242ca3d9c4e51b0a3f247fe8d6308de148c7ad8d25011a0cc419787af0f661efc43c87db1eee1f8c859cc2f00561fae28b80a68fc712e497044e59f92143490b8fc928a230bc01080391eb634940468331065a0cac0c4951908de13942388d631aea00cc7c6940501ce159c67d8123247a052c3f587e30fd2331c4208f630f8a06947bb80691a8a0b9c17183d29eb73f2404690b31b0a5144074850d185e3d6c7c680a5007200746b1846f2a3142ce8598021005230bc6b180e10a263e2a859cfc9216600e4a4850b39f9242cca48cc2f01c25242859c5231f92023485981892a3211bc6b18f8d01ca33eca5987e31ec649ec0d38cc6aa330cc419787af0fc65462859c5231f920234198832f1ffa358c23784b90f5e00343df90b319f603948814ffd80663ff2a8cc189296606ac67d54b386620caca3ac14b02393f267e482951a4944a626291289f930a7c0468c6f1f9230bc01c801f0542362ca8d846f08e2358c983d3a91ae93f266378fc9053a35127e4c28b1f921f4c8904fc985163f246ba802524170114238808d06620cbca594fc98516482c0288fc91ac600bc26290f6a4170cc41958143004a06749054fc980a20a2c420951919f63f246c2828b004e025485d887b005a0a846c586c126f612c4a3a4fc9851600b414e82a11a8a362ca8e8d7500a2132c9838d63004e50443e988412a3233ec0768fc8aa330cb4195819b2a314c1e26580510a6212a40169405260e087c2c5877caa3b0a846c5808d08e20114012951b86620cbc9629410a50716a49415519887a0f4aa8bc03f274d545628e84b72825544e284933caa2316ac0d485c0aa1f0a5c1ce82d305013dae0778f6aaa1b1424a0a550ba4ca0212a84c04b01a63f22a83c53109514e46a71939129f154160c084fb01854ee606682a727713e0e2858f82a50f4a1c231550389ba459aa80c039220553fe28a85baa357199c8d554e38a3e538aa7ec039244d53ee2ce93458f7a23943b3505788f6415a13ec1a70b56143429980d1268a0294008801304fa0612a7cc18b24d153de15c8696a9eb052c0c5923aa9e700fc96a54f1a84622daa77c5fb1edd53b629086bb0a8142d626a90b4a38b0af48e250b58c3a42d2a75c5ab03460c5aa74c5110962185424954e78c2a4eea93cc50f24f15396428885b1f223d8c3e4887d1eee4b8603682e90a8145be28b92e082fb05f48b754e38bce14fa99bc4b5266d538629680aca9bf159ca105165a2ca0a0a795cf2b10b5537636a8554a45706f491554db8e8a1d9aa67c715299d53663948ffaa9af08fc3518fcea9ab1c3ca69c3830e7553461e7833aa99f19f43a283bd0ec953361c1873ca99704fc0ee54c990723ea2a63c70d0e755316389833aa98720e47f354c18266074aa5fc1911cc152f6134822ca977148c9a8d351047552e6413833aa96f1ceca5ac767111a2352a31c52f28c54bfe38692fea9674b1404a54b18f0616fa911c01f0072488c03654af8bf6487aa56c0410086201aa55c27101e552a63948fb8a94f1f0c034520b823a482c04c54a58f161a52a51cf911069247e48f801aa09b071c0cf904d0142005427880c29f0f0be47c38098a8a3038ca28549d85fa3e1c04b5371848a0b7a04fc6d1013d22660e088991ebe02ca952c0b1254a0be2816d02d05f109b6016833d04da08a2188c05126e1027e79b8f3b013e0c42a3cc2f706f60be2950cf21051a391204fc09f1bde134402892a11dde00b4a3ac2711f5d4a863698f0d013e37bca3a8e8d058e148435c85e70a8621e47b192a086233cdc79d8f3306223a34a3c949ca9270a8c9da5479a8f2027c6f780df1dde148402286d31e1a0b1c7bb8f6310f2524aa50c1af27a9527e0d380a6a93b3cdc79d86d31e660c4474694790a42011478682c71eee3d8c43c809f1bde1ae407c936d292b12c4016827102b602142cb8599009a51f62ae8586a8f3148402286d31e1a0b1c7bb8f6310f21f7c41087d92176027c6f786b928f239149b684b104e2021c0ad90051ddd51e63698f0d058e1ae4a3e8eef28f2027c6f794918056145c051547d813e43bc6f743118622391404f8def28db032c13884e328d9484e9e9860086231b4c786831110f64f2425886b90a42150c04f8def009600b4138808301a651f2188d0bb004a027c6f78271005a012c04a8093051608b432181970106034c777409f8da63c3435c809f1c8a007c3688f3706223ccc45b88c310f6062485d809505160a34a488f211d8a1e0c2d5932b0b7d0c4604f8e450da63c3479d831105160a34790878324263a348a787d9217608ec0c881971d8a3bbc1cf84612761484e04f8e450da63c34188828d1e420a2c00f8057292a3bbc90982db2937097ca4cc6330491525604f8e4528ee5252a4bc5ab264152563688f371e761484a49c6b90bce150a909c7831aba358423081ad2762)))) (q (q (ReplayFast.packedGroup 6 0x55be28b81a726fd100e29a84b100ae3e3c3188627095203f47128e4f1c62394486b930d0d7a196409f82bd05ba42b42c081d70a561ac445c88bf0732208c137840305160a3c01d9329067a19acab7822a88071a0c17c875f086a10f401d829d067a100aa9dc08f2a7555ae29a84b100ae3e3c3188627095212e4ab4956b02f716142c0805708f20a7c018817b003642b4137822d0c361c24088866b2ae105ee02b8479053e00c40bd801aaae30a7c018909b04de0e9c116956f8c361c22ab6c42b03ad55ae07e8da31b2e36846ca930d0d7a52ce2908659296555a62588e82a9670af4a594e8380ae14d425485810b0a3a0c7c78633005a09c413980850222057c86890ad2075559e0d9913082f744c4140842b02f6075a741c04b019600ac7415423a84650faab2c2f90d62558e439881aa9671ac4a59943eaac34dfc2dd87890fe54dfe2df937f0b79557e0cd81f6aabb012c0169014844f089c00d555b84563f0c1935559802208b2aabc333046147be01b91ef28c940361b8840b2019555627a85030d2938ee02a8e3aaaa71cd439b8057095d55460e381828d13145434886890d2d3f4e04c8fd30909553e290851d1bed5536013954ba55215028f5c66723d55526290851d1ded551e25c84b31b99551639a84aea36b14548da55438a2a1a3c28185b8a5c313c497055418a4e4c9a6c5cd8b29c554fea7c8dc0aa7b147ca9dc5a1101154e60a19537849601c2a9ac14b25aa001c08e54078d92501aa8ec2672a3905b62d081b702d90a1633382d5050954ce19b8335030954c62598540aa5f12cc9b650b18346071c8588f9ca81f1d7ca074f798a16199c7bc552d8e4e3fea8e8c5af23a154ae0c88092a0e706a4839517d850e45f41415529a17621eca1f55278ace4ff2a1fc5e7287d23de28a88f6aa4b1b148d5552389ea140c34b5521a662024aa8fc0130451547619e822aaa3713c427e8696aa3313e400d51a1a0064682a68c56f0b81102e39b813f06e1100e2018175081553160cb921ea97b1b248d554b390e621e2a54c0270966362c9b652998a5a4a62884c5232211206625c881891931684464538583224e12980c70d260123a635e88e89ed713847b554a5804252ca99bc529266d528638a94d0a78300a49e054918e1e1cea9b3c29326cd4d961b09364a59b1464966510d81b2443298ec42f2639511e156918484330cbc10c47ed865e1fb23d8c32f0f61076619581d8a8870de4a62542f805a511a826c0cd20994d1e2949346a6530a7499442af8a2e0aba978c29525e14c3e20c930ea1e343c424354058a2e52829fcc3ef29514f1e333942e8a2700cc9fc44978a26125a983c6690bf14c163919304a5c313f434a52c5854a199c3648ff4a5870a9495ac6670a2a1e2c86a520b9ebe05c2864cd8b0a813fd628a94a49f930b7c1ac825f1f7b0d0c1154f5b8a2a4b0a6c5cff5090d361614d8d758a2a358e36486672305351613b86c90c2e331e2718654985f4fd49914be38a2a1dfc5d8c5ab034616fa5d6c75f0b812e960e49022974314c4a0b4b9788460b7a5b0c78b2a2123de333878b0d2d1f8e35e86b08dd309c404346e38cb219e435846dd8d9615522eec69f1eed13960168f6a869b0cc41978027258a4c8a1a5c02d29790d161a58d6308de13946378027011a0cc4197834d26461f2c3d780451aea0d146c28039185e1f3c84684cb06620cac091811d0ace43221a6c18909ca31bc1a28d851f9206740c88d45198e14242d585bb17c60ca49948669073e34e42af818486970d1485a8d84868b139463783451ac60d2c2728c6f004a0234198832f1fb630bc01c87af08e24c1a1a5c0250f96024c0c481912232331a1a2c6dd19f613946378025068a1f8c6928523069a0d2c3e5885110f24f040499421090e15046a281890ace17721a5c7e31a4a1b7467d846f09ca31bc012808d06620cbc3d7803906951b762728c6f004a1f8c69285231f9240140cb87cb0f9e1f4485d8f63211a200443d94b3185e179c0de854303ee02c435c8435057a09dc18f45dd8cf216f43c58d8a869b12e41a5d107185d0d162728c6f22561f8c69285231f9221ec5cb83451ac612e4617834b0a86179c7ad434b9a4a30bc13b834d0dba14ec5d68fbd16c10d163f18d251f920d2c23f86e9068a1b743698bb10e7a235444285730ada2e921a5cb970962223c3f185231f920cac29d8ba10af20d2c2cd941f0ae6143c18b86190b722e549828598869734947e483450dc60d2c2ee85df0f2a06f447b8cfb1f6a11a42238b9c974315cc2c74b979f920d14371834b065a482c6b184d7172e2e8439e88d311de1e548d68ba2a41721ec29184e518de150435c87e31a4a009c3da920b0bf635d490bc26b27953d6e8838cfa8fc73d6c6c58523242e4ad43e590bb1ec621ec2a1853f0d7212c417086671f92185c3f184f10d254ad67ad8d8b09ca31bc054912105c20a346a28667224a50bc21482df0482145430b944285af508416b9322a47b11bc46852179eb6362c2728c6f242e179c67d851527364ad46a2859b0b560a344648cc6a42f3d6c6c58fc917c60ca428a916b8ade15d43bf91f721ab1b1434a4f5b89ca31bc2918fc90d823d6c3e790bb1f2221ec9bd8543096245ac6b180270f6630bc2f38cfb02b616642b3848b0bf643528b5c6c11eb642ec43d937b2167) (q (ReplayFast.packedGroup 6 0x53cc7265151a5f64f24726492f91421b0403d80fd080611bc5f38da30a4219649e4887b110221e47ee8821125e0af48508d9905b60a7494791510186014c8fa90aca2a3228403d8da30cb2100c23791f522a14a3e27e9329251d47d6137833d24b208ac00e91f4a2a32f9c8688d9320f3023ca9e492f9b464f24441880310f22174440882110f63f7441f86590a421b0407e846f261a367483c8037093e12842bc9151207613f41418289053a46b46cc892f0d564282497c92f154a175c419515180aa014c9e4887b1fba21e432c852108de4ebc0079150a75f0744947d53b1b25454601484870bf64de42b38be706e2434c117838b0b2541e606280c109fa06cc141828905160a741ca812f1b31228603d8da11c66389c6338c6b01fa100c72988a11c9640e62668c518bce2b4a61dc29d067a08c2450c023279221ec7ee8487090a1c6c43e87c310f2217444088bd0d7e1484a8b9413264e18a4315860302a205242ac889b114220dc8d487bd058a1e3c35946f9916e059e43e87c325a901ee03d81670df231920b3c07b02ce1be637c836f0056032c025829f22a2028c27884f32072006c0b981108de71ef4469416780f6554c201846f18da312c62e86c10a3a54c443d88791fba31d432c953b1876059caca937882cf147462586c1188654c4440882110f60e6439a8c51051e509c340824b2b9501ee0b3807b20f238c203dd07902ce3184ad7802d009601ec2718f6680f7059c724802d18c23894ae6804b0806149472886590d7a43dc03c807b02be055c014928f1c2e42b4ab4803b051e43c42fd822f29b20d0c37993aeabab012c87bc02d09c643daae6c16728da393a8c9c08f23254a3621283f308d541e694690790096032c015815f02ae0b74ae65079a0f213f482a55d3878a0762ae6c2db06e20a7cae655d18216006aae7c333045d573680b80a282cf51b40b355b18d7e24a28a5c5210a3a3d0284acfbb0e79059e13881671c66100c72993c910f2217443d8fdd2b62452c725412f887a4252023c101008e05142be812eab9717ecae3c4e30ca1059e0b395c72b931aec71a55c782ce09c427180292b6238bc28e840308de54c443d888110f23f7445e885d090e17ec71a86510cb2189cae2c4a1093a1ab400285d526a9570e32c953a82cf059c28e86c12a6221e442e887b1fba09c4201914b89c614740149379090e159c2fd86510c4e452c24e550b82660dc284ad379033242541e950a1851e4282845c4e32a15059ead88e230096100c0b38e4c98af54ec70a416798ae316c9e488811106200c410887b1fba20fc03983990cb209c401686c108fe138c042814321164de42b4856b090e17ec2fe9387045a0ce4145829d0d0638e43b0843d0332210c17c81f307a6047441d82c502ce0e6aae0c1b72b6956fe0148486ab7b46b414455bb833241baadcc65921e156de0d99146ab6b063c83755b390f250faad8c4792aba56be2678e82ab5b560c898842508661e9aac1c43108461e9a201c4032b06554cacfd59f184a12d46b7559f897212cc60e55538a6a554aac1c4030962567cac18c64ab3f1cdc39a84b1009612b4259958318b9562e6ef87e71b8d561635f943e8fcf1aeca1f440388061f9c6309585184212d4ac58d6a8fcf12c425c84b30fce2f9c60c958b88f2015c01890148fcf1f9cac18c588fcf11e4aae440388061f9cac595992b3e56aa974c6590d7a4ba2ad5cf3d096a37e2ad4c2a30505569e2b3916eab3f11bc82595a32b3e12d46e78dc11bf6023c2d0865910ee1feca9f559f9de63b2479f808f0cb2567aad2c3390245568e28b95a1834e4162acfc5a108de53e43fc908f09dd56766ed84b51e2155beab7876f0ef63db48b7559b8a2e527aacccd9f096a3922ac5c4b12b06562aacbc08f0b424662ac8cf6129f1562e25884030fce562c7188e4f1c4a012c29295911c2e4a3e2d081b7011e317c631846f005a09c404281430052062c08194f90fee1fe47b0908d09de1ff408f811d0cb619740f9856b0ad21bac21e843f251d56463f384b10806562cac88e4eab2b159cac9c1a9273156462928e311c4a012c258802d04e202140a1815f02ae394435e8659215a55a401d828f087a0664ac887ff117207e40f985d303661ab481d862709fa092414483a524c95646014839900e61a042fd8481270e563e19c8124ab1b434405c8248ab17560c7245589853e02e482a82810cd64c0aac3d35510f1434e12f90d2aad7042c0c347e7896612e4201847f08de55ac7d295471bea3764360943f10f21f9c6df808f0b424d546fb47e78d8250fc440882110f60e640188df7034a0a7c6f1828f284e1f9c7b7556baad65616258958384e241daac0c6592af155ae2598403096211fc7e28e4b1c5e1b04a1f887b0fea55aca7c8e14aad738bc360943f1106200c2f3804b2ad613f401682712652021471c81432aff10f4abdc19903f155ae025802d04e202140a1815702be42b481d81b303ea066471c9569873e0a741404403aad655a4abd8402a2c300c48b0557d8fea53e2851c14b29f2062c08190a2aaeb023caba45df836e16842ef556581920af4ab2557b8a6a12c402b817b9f1e18c40bd84a8aaf3023c2d088770ff653e2abbd53b11590696151839f034a4cac9b49049014d55d62d09140aae710f401d4de58a2e3792ab8c5ab0305) (ReplayFast.packedGroup 6 0x63c0f955958c7212baac4ce1f090d5066237885d10125064250528f872a05ba807c6590a4e20226f2c6590a4e20ca5d6cbad0a5637ea5d6cdcf08de37ec6fc86592b4629ce6e095972a7d1f1e0978e510a5604bc201807b0f8e216c3e48d9f1c4a29cc96a47c7880604bc03d8d9f0046393c24285671c4a38c472886590d7a11bc0a58a7325aa1f1c3df87c510422174a9d88011c2e564c01d843d033256bc0f981f91c921734aa04a739c4a367c0a58e3101fa00dc01f8e490a6a13342548a730b0a05841c7838b15922af456b843d03b105ee0478832825f01ec201812f0a3e05ea2a2d5a7267d05ee0bd8de50a8a403c76f86bb0cb200c42a0846f10f621e41cc8fdd2a764cfc74e85671759403ea718de502f64a3c2a24bad8a2e069c2d580a7201e17022a2c46f1b8e377c35d85210cb2151443c953b1b72151443d8fdd073200c428b85ab034e029c9bc828b0ace2eb43414fa7804621ec7ee848710fa1f0c43c885d007e504ca8b806d02a321bc11c81511f4d37960bd8edd2b123c4ca71853500ae11e478d852110f221c426684a91f1e179c2bc85810c62177c7598d1f1a463792ac4c17b1dba30f46ee51cd8a3a4f447b8c03f0a3a008c43d887910fa3f7442e87c3267e121ca0991cd00d9338e43d8fdd267e21e42b3887d0f862174aeb954098870f440ec417b98865654ac48ce300ae00c423c90152aa614d4266817a99c7338c97d8ce7a7923bda671c02310f63f7424385fd0bfe17ec99f887d0f86220441083990d82501484795df0cb2578c6738ce31dc60a3c3418c4d0ec2092c038806d05fa0bdc2b4814f028e00f42078f70abc7008c43d8fdd090e17ec36095ccabbf008c43d8fdd090e17f42ff933f10f221741cc86c119fe33ec77b8ee9157251549939413051e1a0c2ac886f0ec24522ac4d5951886577caf0805708f2501428b803119ea33e4011887b10fa3f743e1933f090e159c2fd829f189a416405182310036092cac4838900e244c40a190ad027613342ca55df9dea577caf0d3c91df9577e01f802310f621f47ee87c3090e01b462bc5fb18ad445699f95170ace4452ae1c51f2b85403e145900eabbb13dc82a54278d820a3ca1355db8ebe16f2aecd3272baf4fc4a8b55cd98ae5152ae5c5790bbd56be21e90a1033256dc0f946f9807e1be255cc03f15715656a718c43251f008c43d8fdd090e17ec43e87c30296315c03851ef829654d40388339049608ba8e5c77b0b7145461268166988b063c0fc4c43988637446e986590a424f24237887b10f23f749bc856722de54ec6db4c4398863114a71500d8cb21a0a622c0291889387e2fd8c4c988b21ec7ee84870bf6220441087f50d823114147942718af092c626c031053e08b2624c65720a93116a02851720b2069ca7c8dba988737f49e4887b0fea145c82c81a7188353e46e1479182261eba0b3c5eb239618b2097c07b080604bcaa98beb188631b46258c5d25f600fc0b3412f80f604bc6cb8e1d08061e4429a8e2f187b00fc450c16729c51e4603d812f1b2e008c70e88a101fa100c71a86bb0a4219642a0887b10fa3f743e184870bfa56542908541110222f46248c45018a0af435886b30c4e1e444788e2e8f23008c290854110f63f74243933f0e3621f43e1887910ba515499395170c561564094815104a2202c41787910f792ae628e802310f621e443e8fdd10ba1f0c99f848728264c9c036871b04721564a0c492fa9aa20fe45488da825f2284360807b01fa100c0978c3d1b2a310471480230a4219649e4887b110221e47ee88bd10ba4cfc243871b0bfa20fc15e86b10d6624bc55c853522a2388a497c8a1025e38a432c8521080601ec6ca93c9110222f436080fd107e0af435986b110f63f7401184870bfa015c4978e22957304bc714840300f636549e48881117a228436085210cb203f441f82bd0d62189c359887b1fba008c24385fd125e23c4711492f804638a49e4887b1fba121c99f871b10fa1f0c43c885d0a42310461e9455264e545c315824f0ab204a43c787931ee120fe3608521279221e443d83991fba4cfc01184870e3617f42fd887d0f8621749868e2328aa504c99395170c56093c2ac8129107e0a0c8f784fd018920fe32c8c41187a0a2c14e86831c3e1d8444888d5100a1cec1628ab8825f2284360807b01fa100c4978023025e0af416e82db107e148432c93c910f622047ee8821117a121c85086b10d6617f462b85351899315e201892f025e01ec07e88a1057a0b7416d883f279221f43e186c1110256542908659117a1ac431388f1201931363978023279221ec7ee8487267e1c6c43e87c310f2217429084fd18ae38e46269151a8aa4c9c315878f0f2615f412785591ee1315e23793290296545c62b500d880624bc03d80fd114204bc15e82dd05b620fc9e486c111022084850887d0f864034a798e38a01b01ec07e80c308062284497812f057a0b7416d883f279221ec7ee933f0ace21f43e1829d0296545c62c91f5201920fe360928f00ae14d486b8545251e31c4360887b11023f7441090a11c7e0a748fa84cd081612a2097c92f114201ec07e8403261a454443d887d110620fc7ee87c3100604bcaca80c0825f04bcacac03725a904be0d9930d018a13f4141828905160a741ca94f3025e38e29d7c2c51ee14a3e8a8887d0f86))) (q (q (ReplayFast.packedGroup 6 0x39448298c6b002a54140b895751b3d31ae03f8e4f1c6201ec0b88d9f1c92394432c86bd0046319463080c909f213f4aba8e1705060a2414e801b05160e94085810f02ee43c486985870bf608bc63595a729b2165aad3c0c909f613c463585bf0b1a3f0c10855758a4e00fc32c802308de023c2d0953b1bca1efc428885f00d6121410a9540a0a7149c32c802308de071c1008e17011e1684a9d8de510a2217c24290532a8154168728e1698db19643584c5d8a42147478a4be9801e004406681c7033e541203fc07b0bda01fa55cc5870b2d17b6018903284f30574856417189c6542203fc07b00fe12c425c84b304f2147c2f68c4b188e365c0b88e2e8bdb12e425885ed0a6a015c7c786270d8211bc29e8da30cb22ae498690b1057a55d46c94ab997ce14d402b8f8f0c6618c425485810b0a554c23c8ab922620b7496585990aea1c243f9866b0a0a11542d9821095732f9c0e380b9040a080480185990aea0444384826f0cd60e4c00d8223050517b623f812f1f4914f60ad90f684f331b46348da11c9605c6069815b010e435c986827917d101fe0b8807b00fe38cc28f95c91c6638d4acb8e2f00ae1964237854110f6220443c8fdd117a54ec478933f1c22189c2b386b1057a31aa10ac56727e101fe0b88e331c6a1aec03d81711c66365c28f85411c6a19646238c4b08de21e4a9d8e11034601fa0b8c21500f605c429e851f0d82150400a8be500ae2ae42f68e4c95731b0432c95a68bdb21e442e93270e6211bc70d8c6f157254ea29ec51f0d82008c2a0887b11023f7445e84870bf617b415e853d0cb21ac431388f12b4e071c0d185ab2a660714aa890e5085209ecaac824b21a6515462e55a788de150443c953b2b2e385229ec02310f63f7424385fb18ea31c4ad38e1b038e14f2ad3cc6f18e631c463a887b1fba4cfc2b3887908de54ec55c8e4d05ba0b6c2668f71a59616622f6c6c10a8221ec7ee933f0ace21e42378c6b1ee21964a9d95971c2a14d4266930d226212a47c78201039617b2acbc5412aef21e443d8fdd267e159c43e904f8f862174aec4f7190f63f7499f856718d621e42378e1b18e631bca9d865715720a0c726829d0a6a44c414491af07521d542de4c6b838e068c23180c898cf3dc499348f18a6a23c22f6c581094905c66358c6702e2005402b8be51c96386404785a1209e17b29bccfdd10ba4cfc99390538ace3dc62bc85928bdb147c011846f0a8221ec43c8fdd106621747b8933f090e17b4993871b0af646a20b8c171209f1afc72944ef8286413a0b8c0230a3e150443d8fdd090e17ec99f871b10f2319c6358c6918da11bc2b48e5302e213bc201953b1c3214f60d185ab038a5544872827b002255648568389046113be38d8c6718d6071c70c953b0807197c8d4417190f63f7499f85690046121c38d856710f2217428f8c6718d611bc0b880c92262118c72581a3007e128470c85eb235254ea0b8c87b0fea21e40d981c71c3254ec2d081030cae414c0b8421588063684360807b08de147c10a8015006e015c6ce8be51b26023c2d081031b4619649aa8de509de214443c885f0ff24de429e849f0ace17340b5939b032636625f2c1c721c91ede3af87a6842b01ec2018da10f6e2f9c5f58da30cb22f9410a815d02aa42b2902c5a125d1085603d84031b4200a43db8da30cb22f9428f846f042a48142b3848510a254ec6c981c72833068c1075205a40a030c10784f109f6068c0d685b91b2636643af808f0b42499e14792e8a40b2f9c5f58be9839642b210ac07b080636843db8da30cb2147c237835b06b20d5c5f49379042a47be2b3904f899a16625f4c35906b62f9c5f588512a76364c0e3904e842b100c6d0807b1b46196428f86c117ce2fac23793790ace164c2c386ff0f3211549cd87a7042a36643af81c7051e364cabb868297cb147c23780c5018206cc0e38d93011e1684081953b09de21443fc937902d6159c0c484628f6f00a428f86c117ca2fa4237854110f621e44418fdd10ba4de4243871b0ad247bc00a803700ae02d48728d9d1b26128404785a102061edc9aa823d283147be28f86c10a8221ec7ee93790ace2f9c5f591ef040e08040ae815508c6499a8f7c0290a3e1b042a0887b1fba121c2fd93790ace21e45f38beb08de368c32c953b1b26071c0d185ab038a554487285bd04220e940088fc321a608ba8b0c7270685404698285b89f3f53641a187230b791f1e3c187ac8f8b1bfc3cc440380f604be069804b02b6481203fc02d01a6012c0ad820f00fe07340e5826480f7100c03d812f0f8a1f1a5d6d28f050d1f163e28bad280a00ec28b8edb0046404475885ab034e052c2dd8567090a3e7c42d80070f924b52808d4050076063c018802329f21fdc3e1908d1f22121c2fd91ee9f3f12147cf95a69163121c45886848f8b2eb43e294050a2e4044ad08ea4a0233be401d828f004611bc04785a10326040c77d86590d7a14ac27790f110624ba43fc85fb104205bc62683b3202134d60db95968f8b2eb4a02803b004634d43e087bf0f8a1fd47ee885d100212142b3843d02960664a7c81f903e617442e6916f264e3b2402b91609a6b00ec21e80230296066496a907d006e00fc8b0916f0ace12147cf8d34a2c33b2423c8535099a12a42c2858122c141f60db907d29f1569e0cc811eab2f) (ReplayFast.packedGroup 6 0x1fe037807f155a2af434d91ef0d721aec9548c5d052655d47834c5d804e4c4404a936f0bf61f3c2b387c32742133462e904f1e294e862cc95390ca94aa635d8ddea3df147c0378aad157a01fc34d92a923de4e84013846f0a8221ec44088791fba22f4a1084870ace19cc02b82930116541447884cd0c4e1b8c15e9131261a08042cc55059e0e4134a9e8eb4a7430a4c62e854110f621f485d8fdd0f8608eca1093db1e0241340c88eaea45b230ca54936d245a21f4a829420a55301bc03f8aad157a1a6c6ef85210cb24aa41498dd5209a36e4045846f0a8254f443c52a99bbe1484aa64ad9a5524db234dc51f1bba566435c8d1f1a461a6c78980570a6a4e8234dd5990d72009c045846f1e3655dc29f904f2bbe2b64243885110ba5454993869b2bc7171440455df811611bc3e087bf10ba5454993869b2bb317144194ad98bf60a2c01390db04961934313951510be42ec7ee809315b25082827c027012a4dbc3e587cf0ace413a916c85110b621743e4951521b648b4a8b55af8c4e5452accc0271e3614842a0954d10f621f414590bb1fba1f0c0499421090e17ec56cc117032201c4acc8eb2957b2ab403f806f004e024407e95af157a1aec76f851f0bce362c33c8ff2957b147c037807f155a024407e95af2bb2009c2a0954d10f6220414990bb1fba22f40499421090e19cc33e811b261a0af4aa9853500ae23c426686270c6212a456c8abd0d62160419987711e0d576601395d918ba150443d887d21763f743e1809328424f6c8028ed8abb3022caa78dc71bb2575e0cb90e2ab5f3b746ee92b720723c4aad3c51d25cd2ab6037802718c62ab28e7c1ad0b79452e0d18dc2955b2ab403f806f2296015c29a9553239e1ae435f8d8d274323c42668633095216148fac4550f5a1eac3a7879925da10c489851cfa39e009c8f793a1012650f4146828b004e21ec43e8fdd0f86508424385fb23ea045c0c880711d7a5666125955917c947d6aa9853500ae413447884cd23ea18cc254858528f6064466155658cd60a0a8e7c0271bfa4f2443d90bb239b0254049828d2399452e556806f00fe009c8a595650d721afc7a08dfd239e02541468f2f2aeb11843e35565a296009c2a0887b21760254049828d239a54247938191209a3b2aa84c54110f63f74a1080272176024c43e95058f864f6a8e6cde70322370c826c1c720a52ab603f806f012203f48268aad0d7e40e477e4aad80fe01bc04880fd209a435c986842f2aa614d402b8027239a0a2c47884cd0c6612a456a85850c7e18dc556822b05da0ccc5649267870e0dc28e6d3a101294136037904d0d7e3bf47a08dfd0bce4732826d14b004e150443d887d21763f743e180932842499c8268ef527b7045ca8b5267a00a37428f7c51f2a9901fe097807ea28317ec32a407f80fe40a62678be9aaa611e4aae8e8280ff01bc5f4807f20523b6478a90f18d761484826d4770a8140a6814904d0d7619e4a628edea09b00b41388830a053138c01380950f6a42ec2fd887b26da1ae413886549ee301ec04a4f678bf61ed203fc0271dba065c03f4c6b804e01fa5f4c06f004e2fa4631c6c1274250425f4c06f17d23bd47a0947727912fa603784e3005a09c441886b90d7e3bf40cb94af0ca920c601394a926da17ec43d93db045917b60168f6680ff024c03dd0bb10f6538a037c07b0bda01bc03f807b1c9e38c472888311c2e071c35e865918ca31842588be92b32015c29a88f12262189c319852b05ba4b2c829803b051e559462fc435034608425f4c1c72a12004487248318d7a023c32c8c6518c212c423787932b32015c29a88f10952189c31986310b0a16042d0852b23de20c415e88bd0192031435681cd0816081410088358f1a434c1c987a70e4652023c9c02d2a111bae5f4904c8afb19640b8c52b2a7501be037803100f640cc037c07f00f6393c7188171002215f415e86eb1ca200b46cf806f2a091bae2be82bd038e385c728806f005a367a2bec00f00221bac060857d2a091bae007801d08de071c70b808f0b4215f498680c51c92146c728900f24cd15f60698d9f1ca243c4aba8e4882e301fc03d8e4f1c6205c46cf8e5118d63dc415e806f1c2e071c86b902880df14ac35e86590046317c631846f011e1684a9d91ef106a20cc8a087bf10a2392443088b90c5618a42428487007e550487c85670bfe15e42bd857d0f261e3c3758593106e050c127806e9ee301ec03f8e4f1c6205c46cf8e5118d6008c7b880c701820054a82852b0cb211bc04785a12a76499e42884850ace13ec27884630b7206b43af926700753dc603f8e4f00f605c46cf80231ca231ac295930d1c9219646328c6108de07340e581c721a6385c04785a12a763794428885f090a5504a0985670af2189c7b8805504913dc60e692cb0b2531ae03f8e4f1c62394432c86bd00f605c46cf802318ca3184635805721e20af429584cd11e2189c12286b111723f74242856705ba3dc28f7c52b00ae1964237808f0b42450431388f0a1e31964011846f2262071c1008e170a5654ec42891ef090931ae03f8e4f1ca201ec0b88d9f1c9231ac05c95752052385a829d329073e06842818182a05301fc03d8c6518c22f940d185ab0216043caa885870852434c16d839f04f64b2c81482291f720842635c07f1c9e01ec0b88d9f1c92)) (q (ReplayFast.packedGroup 6 0x49f42788a730b7d2c7e148802728221f4c7ff846f0f9619649a7875f26de159c2de8a73834605c46e04559887e01bc04880fd106a01fc53985591de63cfc03788350522009ca0887d31ffe3dbc2fd86bd0cb21f4440087cf211a1f0c45e88210f9601fc045846f0296065c58f84b10902049408f8339000e01a412586510456189c14e803b211e10f440486ad0bb207ca58fc14b00d654d403880370672092c115829d007610f4850915303e5156614884b50f6a17f42ff802728221f3c3e191cd049a00fc035936f08de2c7ca0887cb10ba4c9c2ac94130e5e1f3c3e1803f00d61f4c7ff808b02961e446758efb04321964807934f0e8621b258fc52702963bea539c02728221f4440087cb1ec21f4c7ff8291011611bc6e78c23183e37cc6fd86590a4e403c7b785fb0bfe4ffc15e82c5058230846128c1f1846373c04880fd032e4e14007805300aa3b9458f8371207613f414483a514e53b961b9826f187608bc01d8387071610f45678a710e76051477253ff8522009ca0887d31ffe3dbc2fe85ff0cb24d3c23787cb0116403c3a186bd10424284a7d5385818a030427e81b305060a24539829d235a05d401d8a8f0b8e41ba954c1a30b56554293ec0c9038e3a0c6e0526f8b424e128e6c4b521b546a65f28ec88f231e440355171819206cc0e38fe51b812c7e6108b1ea05317ec240958f045d3a0e292953a963f3094868953e906b10fc03f806f2b5637e479e8f43106a2c7c146803b209a3b3c3f6c03f004e022c23781910206487c04988d10e361f2c42e87af28c208f42f787ed1136180a58fc0270a4e36046be808b08de40bc9b787cb0f9e15a42b5885d1f22518424385eb2352180c404889b0b3e1ef241acdf9007e486c77c443f825e10fa403c4e30bd91ede7b788b50faa504221fd029087d16ce0c693ff04f110fe025807f00de009c21f85b31de643dc0a194111df6149c2718291004e1f4c3e587cf1ffe21748468f6f0bf600b413886510c4e4e1c1168339053a00ec0ce811d024a001c24084a08b6701bc013843f28221f3c7c885b32baa138c025802d04e21edc2fd848b0ace163c465847b0ac2006a3dbc14328221f3c846869b8122194434d819724dd1a6e93e8f4f0d3516ce21f85b300de065c271804b0bda02e4037802728221f4440081b30286055c03f81f3086a10f401d956903ae10cc3c187a68b67138c2d9469baa3240ea21fc07f1e7a3d0c293806f1df2012c2378197200a1f4c3e587d110823d8440094f91d9e10fc87b814302be055c3db85ab0d351ede77c88071b0635fc04581f90b92202432b9023215a00ec144828d072a0e948d683d508d61eda403c5ab1df207cc34dc435087a00ec3c181a90f4e46b40c1443f88de01bc045807f1e863cf42938ef9200a1f2c33087d11ec253e476788010f9e065c6c18d7f1b0235f40d981d1008e57540a1926503e608cc21a843f087a10e401d8807105e1e0c0d4883b11a61e9c7f3873d235a2c7a330c6610b3e20222f2c5ab030d09e60c6925280ff01bc013846f00fe12c425c84b304f217946ec8ddd00ae14d42548f8f0c6616143138ddf0a3e1a6c41a8d738cb21aec04580950fa61f2c85d88bd26aa21ec3568be98b8e150a41acc03180e0a2c1498dd50eaf51ec19e845902ba45c234dc6bb012203f46e394b32619179603f84b10f2601fc2588be904f201fc25984b100de3c4c78a87930d7612cc55e8ed884f301fc25c82790d7e1b046fe807f09621e4c6b982790d821afc03f84b31e8116ce9b98599027e51f213cc06f00fe12e4258802708de1a6c3c98e83106a50443e987cb2176208445e887b0a3e14d402b8f8f0c4e18cc3188291095216042c285792aa611e42a185e5057a0bdc17c8c6d049610d46188279044716642ba87090fe61dbcac187a706e246b43ab8393050e141411185b30036554408845e590e23d8404591310366071c2f285c726aa455c6e245e58bca13b42d086ad1b8920d625887930972009c6fe853500ae3e3c31986310a3e30a431384a90b021614aa991cd0fa61f2c45e8f6108aa4aa415e82dd215a1ad49658834a55344c40d981c71b8647be2d091569f130cf41c94e8380de01fc25884b30d361e4c25c8df5004e504485d887b0fa622f47ff87cb0522306c60b808b08de553c6fb85430cb24d547b786830e8617fc2fe85c70b3a43e4356889105822294a1b4c5d9f12504234dc06f00fe12e4258802701221a6ca0887d3217622f443d8c5d01fa3a0c02b85351f1e4c3431382bd18da50fc6e94c6d8a4231b2741cc5d00de009c34d9411217621ec03f943f2a8d317662e8d7388f2557403f84b12aa63a0a62ec06f004e1a6ca0890bb10f61f4c45e8fff0f960a4403f84b30962022c2378271155a147c2a18ef70cb24d547b785c70bf648bc3564aad804e54a4a08469b80de01fc25984b90962024434d80fd1bea37446fe930d00ae14d47c78521057a189c2f3943f110221e445e88710d6213b4a3f469b80de01fc25984b10d362fa45564abda8ee50fa556c28d0516012c77a8d711ae63c9c01690f704e208a40af8157045a42b4a3d82490502065c31b83e316320b8c585469b80de009c04a90bb10f62ab4290806f00fe009c04a90bb10f61a6c25895530a86179c67a8e82955b50fc77e469b80de009c04a90bb10f601fc259943f1de9) (ReplayFast.packedGroup 6 0x2b447388e1824e106c16488e0a0ff009cad3504984d61b4c814c469205240ee14a831ea0531b4c2348fd38f561eb47b6c74f08621e627a6d0bb1dcb3f7416b4d158da6317e0789092975b13e42798552963f18343844a738aea3db2467c057095121b601385b90b7e159c0c48fd2904b1cb439786ac8eaf1b4432a46b78da24e82357c50920fd1a6e14490c5213d169635d8659255913b6138901a887f1aecadc423d8d761484aa5414784f6556208ec1710f9503060c88171236101fe13d80c080df13dc994406184960ce4115405580de01fc02a8f171a2e346c08e8061028e0a2c149803b043314d402b88f1099a18cc25485850ead051e030811d00fe01540378027011611bc04a8f190a563c5c32c805711e2189c3e987cb117a05c44048eb10b36071c0d1913103060af435b85c70bb213b2030c11d00fe015478b806f00c20a2c149803b1db614d402b8d1b1a2e40143e58f6111e2133431984a929f21614758947b03520e7c2d5904924b1018603f8055023a3c5c03780271db6065c04c87d110021f2c7b087d3117a015c048808b08de23c478c86270cb214aca7c88091d62051c6ed80fd0296435c98681b3057a01840fa41479e3214ac32c805711e218cc3138d1b1a2e00b4138908b03a244c415e8431084645cc358411d823a01fc02a8f111a323c5c0378147052600ec8268f191d6204bcace8ddb02bf00fc013808b08de040c0c88093243e23443e585ff0bfa15a442e900f0f5e51842d2823d0b45051e0378027012a1f3c3e1807f00aa3c5c78887cb023a022c097959d1bb61ed49b7803f239a17fc2fe806b0702051c42e8d151a3211bc293900f28c2156c3158251101619843de414780de01fc02a811d1e2204bcace8ddb004e025429292e6823b01fc02a8edb1e2e01bc0a3828b052600ec68d8d17004e40140cb87cf0f86423410c804b005a43dc138826d0452050c0ab8339215a0474ab481031d61051e03f805500de3c5c7888edb004e02543e787c30432138c78c843f02be42343e98fff0cb200b487b8271028e050c34d85fb0c1a1a047a78824887f009c04a87cf0f86012c10c415f80fe01540378027012a1f3c3e18edb02be0866788959d29e6376a0afc46f00fe015478b806f1e223c640458027012a1f2c807859b0f9e3e4484687d31ffe196476d809109c600b487b82710286051c81d84f10d3617ec24586850ace493a0a3c07f00aa01bc78b90f702be050c27185ed04e200b40cb8027012a1f4440087cf211a11bc78c808b0f96403c42e8f610fa622f47ff85270cb2346c68b81b303e607d421a94f91d62563431385c70b8a1ab424e86b9205245a43d6405580de009c10c94110fa622f44108fff0522051c02a8057087e196435e934f0ebe21b415e82f9086a23c431384e70d5d21b602b9131261a081447886270a56156635684e78f1a1e9a21fc21900de009ca08807f087e01540a384e70fa6208414895530a6a015c6c388f1099a18cc25485850b0221b489882bd119e0b74965855918be0be22accd870ab1233e15e8d871da2064408182dd2596233c2b384a4919f009ca0887cf1f22361c84687d310420a449b7848b023e019c2fd82f721a64a2a436c1b3038e3f947684835834655c2273c02728221f4c45e82910a6a015c8b882bd09ce37ea10cc07f028e01bc10c828d00764134767828b1e86009c23781910206024c3e58f6102e21684111c657175908660378027012a1f4c410807f00aa051caa9853500ae11e410c88f1099a18cc31884a90b0a16046bf82dd2596088c2acc6b908aa450a111c2bd1afe0bdc17c824b086a088a276c27b1689086689881b3038e3f94767414780aa10fc03f806f004e024407e930d057a051ca0887d3117a0864273c6590d7a015c478862724bd0866037802700fe10fc02a809101fa051ca0887d110024c3486b842f036614d402b8dfb1df61334254858503ae052c0cb81f3087a00ec0d495930b1629aa0a3cdf91df23d0c0a590d70366065c80287d1100207cc21e803b03ea1f4c45e87cb08de051c2768657119e4ca47674147a61a0af4045911b00ae139c478862700c3171c35b4055a11e01bc41a8291004e50443e98fff00fe086479f8f6f0ab221b42408659269e1d7c2fe85ff0bf61af46b68d6900aa1f3c84687c3117a20843e5808b08de20243a18b1f05ee0af416082c5028e0184539414780d2053c0a3880511221ec408287ae963f01bc045846f00fe3cfc32c88090962092c03386510c4e1ac415e8a738b361964013846f14e600ec0ce811f02e203fc8d44a73853a06b414184f70b7d21b632c802728221f4c7ff934f0ebe0a443e5846f26de159c2de81a302e23b2210cc83500de0a4402a84b50f6a17f42ff802728221f3c3e191cd049a4dbc3e5846f043250443e787c3007e1f2c42e87d31ffe022c32c900f269e51842ad87430e5e1e442d1c32f1e99086603784b526de009c01f885d011611bc3c887b1114a18b4926405580fe10fc41a806f004e50443e98fff052237ec2378df30a4e19647b785fd0bfe17ec35e8559117a208458f84b100aa0af417b86b1049648ba02ad4110fa6308c60f87cb0116403c29386591ffe4d3c3a1875f0b361af46108c25117a29cc00a805300aa2f9422a8dc10f4e040c2d1878d10da1ab410c80370f5d086611e821894e7))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba466a8cd70a5e238428492ef1dca53ca1a6c0390daa41241708027011611bc1a68093243e42ec33c86731f4e33fc95594f31dee146c84fc4c9282d3e9e3e988bd11c214bc41243df84d61b5482483df03223aa426e932909fa505a1efc18905163e9c15e831f1fc60a0427b850307be16fa7d3c52f004e239c7fc87d917af3f7459fc11709092cb698f825087fb09ac36a8293051641247338169243e17ec33c867d0456137459683fd17ad05a6a878c7d190206240c88e552ad20e7c2d582d1030a0044085925906e101860a5806082bf025485d887b0f963d8c2919297223a07a49e1406180e20184a9a4049a092009c045846f213e05a40af8dcf1846307c7d3924d245a496c8988df30a4a065c04c87cb0f9e21744048f910b3e167424385ff0bfa1ef440588d30bf6149413582e10d321b4c32686270942127402485d704a62cfa92dd22d02be05a48248dcf1f4e009c0cb80990f961f3c7b08f912a7e12142b385ab052a3f8c14084f724b541fe0cb80989ee309ac7b8415f82be3e9c1358027012a1f3c84687c320fe1ed2878c22b067243c27d3c26b213e05a47d353f18bf65312916c2d5213d3e9e149803b05163dc616a855a912b21743e5455b8da6575a0afd09f02d241242ad8ef302be225477d4bd18da6193244ac03f004e4dbc04a85670f961f3c42e87c32a824fc4035415fa09233bc149803b05aa55a477d815f1d49156e0b4909f20923bec295855a90870b54898455b804e41247b880950f961ed42fe85ff26de1964237808b1012156c6778ceb0cc2210c3de889511a617a434c84cd17a13dc6145829300760b54140956922620e5475281b3032252220b4c169004e57f47b84169a13e05a48248fa71ba5442e7ca90e09f4f1aec2909049004e08f42a0829310f6372485d82d52ad2024c0c88db682d33e9c013809500f605a283fc5fb221505a60b480271f4e0254170823d20fe412477b51178da61952885c1972a6a0ce488b50f1832e54d20b4c0271f4e025485d887b29c6427c7d38027047a412416a9131052a3f8c14081690cd64c0c774819d099a2c427d3d09f05c20a2c149922d22160b548788fa71fc63ca427e82812ad20e547669005032e486c08187cb006e3d84aa380c8a21709ac149828b05aa442c82482e11dd23bdcab4907f1d52064411d510ba092009c237953929da166c43d90bb1fba08ec2438485031217ec2b3822b221652cc771522da23648b2afec027200a1f3c85d8f9110f6121c33c943ca45b427c149828b20920b549168ee902d344c40d9956905023aa41ca8103032205a4afdcfd7047548b6135802708de54e4a76859b10f642ec7ee823b090e12140c485fb0ace08ac7f184f70b823f0c369831e9f4f147401f8fa720fe48b49e8823b0cf207b440c510b807e009c35d94ed118621ec885887cabaf117c18f511b80f6401284fd049012203d484f826b0da651f20f0c52310f621e443e90bb1ec61f0c11d911d03c2488284fc091209203d415e95fb2236427c6d88df31b9e45262948045246e3dda84fc2bd05c2009c8a495fd252e40bc3e58f631ed2427a8a4d0491cda4adc748511babf60af4048904901ea009c88d95d7229208f404a87cb1ec63da46fb55d79b5e575c35d8db4abaf14748248da70116575a88dd5fb057a024482480f505c2009c88d95ff047a025483f8e94abff0af488d904905160a4caf9845f1d024adc73353cb84964f2aafdc091209203d4afd86d304d657fcafec28b052657cc22f803aabf71b4c048904901ea57ecafe826b229257fe3da85fb2795452615e828b052657cc22f9148abfb009cafe823d1b6957f614582932be6117c6d555fb8da60af4048904901ea446c13584cd15aa195435d85fb298a39c2afcc13302c1446e0138523223613a404a4aefaab619f457755f790ba4c9aafac335051157ce13586d3064d57c63af886caa3b0aa4a8e53e187064f82af7c8bd110253b2af6c2d5064157ae32b82d51fc557a606c910d08ba0b5418e524fa49e1a1aaf3c52d10115796154831e8b4b009c2d248e381d6238aaefd2cb042d466604585a12332477aaeac051095956e615e9568ab571834acc55a78eee1e243f987090ade16042318565002a12a2acec3e5050d56663189306ab1f09a4a2f558d82064a3a12dc25b05a20c72ac3c5090b7d560e0ce803aaaef040c3d752c780724b1aaa7c1911cbd551e0d98168aa73022ca94d58729d954667b187c3265d54161f28184a9f7140c33495610ade34e2a79c7c10fb24cbaa59c283050213dc1f285c0a8ff0ccc19a8400a8fb0a541905473852a2ad2a01c295050d4aae01392aaa7ff133456a5385804e121c992c5fb20354b9e24392ad8bf62152955c52925cd4a5e81790bd2441450e22e9142a3fb17ec8fe528b896202260758088a4fb1ccc3d5525f8a46552a470c52f00721f2c3e78f630f8602b47bb88e100d5493e01392aaa49b19646fd522f8dae500a8f0c6590d761a0a8d8c6590d761a028d4c567273545ce0ce8098a293148c013808b08de30346048de90cb21aec2a092f910f6220402180451fba20cc45e8485090e156c63690f90bfe17f43178749229145c62b39169a64a15028a9c4d128e5450e1548326a23700e4013852325f2239c33c9296a18b17ec8f0509f80721f3c3e187cb1ec635a46b68f3f0a5e) (q (ReplayFast.packedGroup 6 0x1f3c3e18f9100da121c1c0871b21bd234636a803902d2009c23782e1243633cc67b84dd282e234428d8027031246a49434b1782d20b8490b803902d2009c23782e124363be446885230072486c67b8cf3004e46a40c8819d090a3a9c77381172c164b1a588c1691b6639bc90d803f200a3a4c85d887b29c63a5c584c6d515dd053e68a8d7d210205a4013846f01160b8404a936f0f961f3c3e18f91090e1c6c584814f1bf12c2601380950f9e3e4424385fb26de159c0ef816905c2551c90b8df5099a4b9c58481a31192370a584cb1115060c3c17f830d16422c5c7d98b08a5cf06240ce85bd0f06379a90bc027012a4dbc3e78f91090e1c6c3e187cb08de022c0a7d2970072053c9b550df8bde1e42840cd7d02d236cc74b960525ce009c04a87cf0f863e4424385fb2102545c03893cb1d2542069b7856702861664827947c9afb42040b4802708de0b846be90df1bf200ec0ce88d1a43e510446850df82d2009c23782e121be487c46880930bf61f2c85d8f6310ba21ec9bd93c30d724c7ca2092171be9510604987cf0f861f2c38d808b0072488c910814f829e1e4286fc16921be06746f350df8a460a2c0b480270322067475e8d3d1a8216ac8d490df090946a67ee94f2a1bf06240138567022e16ec7fc84f721bd360623490e09afb11bc6be91a8829f053c2f74d7d835a0a2c22e947f02d258246be81ad05161174a3f81691b02148c0d6845d051605a401381912882121408b9607258e3314b05c1b32045510601c885110b63d8c3e49440ac0f1174a3f8027022e4b1c7fc81b3057a084418f81552a1e098a6c0cc2d0f1206446e14d7d82d2009c35c960701261f2c3e790bb1ec61f0c43d937b1b0235f46fc8f430a5e4cbab03c1ad05161174a3f81692c0e58266c181910f123b3ab03c6b9035a0a2c22e947f02d2009c9bd887b10fa3f743e184850322045c9108c2d0f12370a840c1691b663a5cb0292e721023a140ce93c1243e1f2c2fd826b10ba3a6c32a864d099a189ca308e928f1316ac0d68788a10305a423790811cc206448d4d1a911a1160e2c18564a10306b422e8c9b19320a2c2d58789873e4ec40c287770f12043c8408286ac0b326c64c802710f621f485d8fdd0f864f0404984851d0a062408b8567239e545c9d38e93006e118c2668f8f0c62569ab01d10522f91d5e2988756ac033d3c32651eb8d9247aaaffc04f2181413e28e904eabfb06dc72f55f38a061702af6c6312369551e01380952a7342ec43d87cb10ba3d8c98f93c2a197009c04a87cf1f22121c2fd8277219554767b1885d263d17be11a85ef25b54e8626693a0a98b0624a5751eb8bf647aaa59c4d10951525e90f85fb198d52269738cc683cb07940f692c6a8fb133474954678eda1c22a2fc6c90a2a47aa78fcf1f29e547169bd86b923895106910852328ce02b29f8c78b0a2a1a5a8e2d36b238a239a973c6b9285a3a6a867c6c9234d3d9e7b188e68faf01b42b387d6864f1e2c3444169809209dc016816901de1b542708f6b24ce013c026832705163d9c9e6432788ae3e541934169809200b413b8169004e433cac1803b05264b9a98fd3c50b9a3aea867d0cf052605a402490492b1e17ec01384871f2221f4a76921f032e3ba2973c0990f9e3e4497350cfa19e0122955c5fb28bd05a60248169219d49862fd958e88970aa422550cf9ece563a865d25f213f1ae46634457866608a2225c45f2be50356134926101aa563c321909e82d301240b4828b21960b548674169851601240b48269005a03bc36a84e11ed60c9c22b8229009e0134225833306e2499e39a865282d3499c0b447c788be1f1a933c049245b4fc4ac74169851605a40249049004e563c2fd8487243e21447b1922d1df606442978ea52ad24404811522d804e0124ac785fb090e3e4443e88511ec6487c13490490a464dec35d922d0ab644060d982bd016105a614580492092563c2fd8169243d151e7b482bd0ab50126024925b0a8d427e16a947c9dcb06a4a4b4cd79ed21a8c9a34aef8a62427a2a3c54700921b540138aef01321f3c7c88ee5090d2bbe0cb8295069a01248248cd70dc706746e445478a8e4124024834d05160a4c37185090daa09ac18f846f1fc6140c0cb921f11a217ec2b3822b1f8616e2371c6d504d60c7c6e4828119ae0f64a20921e8a8f499c2a3819704d6012436a828b243e17ec33c8aee8a8f09ac02486d5057a0d3401381970126487c3e987cb117a3d8c2a38db51ed213745d08df68a8f17ec822851b0a8e44043715267857a0d348248da705a20b4c824834d1ba614bc32c826b05160a4c6e48bfb17fe01240138cd70126487c3e987cb0bf619e445e8f632a3a51943588f6906e2189c26e8dcd0b0a12b266bcbfb17fe06240c88db719ae4ca42d5839f0c3618343358185021e1c2292dc0dd2189496629886aea49b166c2df522d8322408c75450f1873e0a02862c4dd28113e9e3af83d69dcb137486246b78666499a1a6c049069a009c04a87cf0f864dbc2b387b50bf6137435b434d869a012266bc5090b5609ac1159559030a0f942df434d84d60d34145802719ae024c90f87cf0bf61f0c84690f099af065c1a64cd58daa13742a8475789921532339c03924350ff612583df89ba1d5a1a6c28b069a037436a826b2bd90d36824829305c2009c1fe834d07be) (ReplayFast.packedGroup 6 0x142b585690bf617f441980610332062c71c88cf1c29018635d85210a8221f43e1887b00e60e6458080610e860a2c8f04b2d965a3dc462983a89ee3052c02b85350d76148432c9005032e1f4c3e890bb117a200443d854109623e3c3138c6d0d5a0af43c69131036607cc21a9126961f09ac5874b2d804612e435d85210a8221ec7ee887d0f86052c038824b090e17ec587c4cd222d0ea6aa983a896034b5401e814b00e254d4a528b2c919f0b5440ac29721e10ea626683a8859b0b341548f70859b012406a82cd1b3e37cc6128c211bda05a425883a980ae14d47c786310c66233c2c285812c790b36135803b00920b34145829318ca3184724853500ae56ac16a8fe325de0324a4c82810cd60ea4868833f0e120dce2c0922c867f0cfc30d822a859b09ac01d81990092035417082d51fc60a54140866b06e644c416683a886e7525cb1c42cd866a02a4aa980572262526498190d1235a0dcc5808b0f162a08dc20e82cd102a0942b1fd0d106e20b64064563d84d61b4c7ca91170c361eac87087970e11442e35c910aa92f12c47248f311ade4504a4b56399c920d347985635a3c23ffc44088b6ac33007c11e5611896605a2ad7c6592b5d42a621a90a8ac03227430255af8d7653c2a03c4fb0b812f461258bd0a75b09ac22b51c98a0a1e148fb4ce391aa1ce2024cf25009203546718d9f004200fc712814b25e2390c25a91c90bf64eb2916c10f2459472614a91c89f3f0e2c7cf51c984d608ac16a8281235a1b4c3d18fc3063d2cb61bb8b2c99c7012424c80d504d6338c8e48c251b9e501c6fc95af0bf6525e0b484b1004e1b4c86087c706d60d6401d81610526166483f8567292e1f3aad7d60102d1501e1359406a393338c02480d5096a00fc1a691952c21338e02480d519c64bc46f64ce3809256bc67184b1007e09ac29380d5200a1f2c42e96010c3a356424c86d30ca64304313836b06b2128c0b091c8ac0312c4ae2c26b222d56be95b8ce380924bc477640498092586406a8ce32b5e3684014826b096653b443d888110f23f7445e84870bf657143138bd0ab8b217435d86590a4e11c4ae24ce3ac32228467155af84d61264a03c2ad0c2e1b24a03851504563f0ca23831f0cc65802671d6190092361471384b319c653b26bec6cd2a850126b0c8d7d0966446c06a8049232a37426bec26b09660354024852727b615048ca86b90f8e4fb46be921f0f9617ec42e95af0c994f6e43d887d21763f743e1823b27b64cfab0cd6352c3203549788d9aac3358e4b1a84b71b0a4bc4b0c8e44ac7358d4b1c563b90fa22dab1cd2f11c4158de3de889b0c0958d6b1a961b01aa361480290bb10f6065c135963709624bc46f786590d761b4c32a87c70bf6378414988ccac6f53b44598deeac6b0354b1a92f11b9558d68ca92f1003e12dc77786bb047a0a4c4618ee103220b54ab48ea0ac67187426b8654a09f12cc3bf904f05160b5ab18c6d30f8d58be313824b0c99228601f84b31141550e3bf85152a864b4c347562da3ee15bc9fe562b8bf6550ab14c4d70c9d585e25b803f2c2d589e2b986cd25071dfc9fe95430b4e4a0ab12c4d701aa15ccb1254f3836e53e42d094f2ac4b1b4c2cc858f026e05841ab838f21c1588e1ca8284ac43179c34e561f8da61eb2b0ec1b71fc9539e26b94e6ac3712dc95b5619807e4adc72196178d764b5495c942c9e931e8c7a4864aac2b12d495b56138536358ab08cef92436393ab07c5ab27f95836313824b0ca5582e26e9512a2831b4c8a0560987060942af4c2952bd1581e8fb93f0a0ff009483f47fb8ff653e2b02c1b3038e3f94763489388ee00bc80a428585360a1234ec5a1036e0634045852b0b66024c00587cb217621c4a9e887b0bc21a74a1f47fb8bbe1fec449518589fa13c48c2555b88e255e23f2c7e52361556636990e0aa0f13f47f15505805a115aa79c7f5111e1782a62c52b2af1525e7c8848aa913137ca89547f9b1a363c1b8547d99ea33e41b84689804e42ec7ee8093090e12140c48688a8e31dfc3d4545f8266075aa20c6b90a814f2e3c59072a6631e0c83952e7852e0a0a955d33101294a1e0ce81911b75448e134802d2246563a916c56f0ac9485ea968228a35308acaac9504a2030b4ca3850df80a2132ca8350cb890e1214344c5fb0ace1a226bac2ad1ae9427e28e931691a3043c0c2414f91a2009c04a87cf1f22121c2fd945f029d42063bf95428dc7065c37148d191a2053a6bac6c904d6185caad94069643065c0ce8e6691a30a2c6ba42d78a2a1a44aaa94c50b7d053e0a78b17029e234413b816916420b5c8658ef9032e4aac90f42d7829e2c840b482d7245a3be216bc14f11a22c8416b827702d2009c6be87cf21763e4443d848726f63ece2fd909e9afb40149e08ee685af053c4688b2104ee3ecca4b88d10a460a2c0b4819703223a9c16b8d7d10a10b5e2d5828b21021f2c99582d6a103148c1458d7d9ec635f27d9c523051605a401386b926f621ec43c90bb1ec6401404981911d4e35f6811910121e12c86883814e91a305a44688e97162f1b54588c0ef20b923460b491071cde065c13b90052176487c43d85fb2911053e0b4814f162223446e890050f9642ec7b1887b29c637e436a8aef246a37d2468c14f162205a4013846f01160b8401c8b1711a24a5c817936f0f96))) (q (q (ReplayFast.packedGroup 6 0x4054558829f0df52ac608482e106be0d545e0846b24da3e4c7f78cdd1aba34b421e828f15613fbe7c98cbb82120b8429c805518730a7c4754bcb866a44b25e0c03124da0ccc19b83ab056a08c411486471782006c23c874d13ce07645144bc180620ad419a86fb173b028c27b909a8df704241708539066a1bea37cc4b70df123ae1b0835f066a0b7c14046fb850202dc07d415f866a4cd2084c8eb02121bec5ce8ad102bd1fc623b80332029057e0af8c990fe22c0461a47f197de525c9788c8882bf2f040af900483c33d94991415f82be2f040c693f482bf2f045e5804503c21fc461c801f096e057a61cc2cd17e91fc60f08bcb008a2f0429192291872025c0c48b248bc312cc0a742cd964a062491f809683c32f2c24c8bc1051607842f082cd1851178614582cd06c20d8c19b805d0bc2304401a84770035078604885230a72017c00f84b701ea07843f8853f03ca08ea5e5cbc117963fbc6618bf51976525c9d48cb49fdf0d7c1b181db19c92f2e5e08bcb0f9630e45928189012e0a2c1664c39859a0aa41458caf0336025a5e5cbcb1871339619a83370bc930e67b18523066a0cdc65d85ab030e06cc05882bd17f70a541404bcb866e09ca5e0cbcb17822b1428b8bfb0f7e30e48978bf498732b1401c814b25aa4e9c258903719692fee56285231ec606f45fd4c0b8a2e44ba5fdcebb223a32ec5e38bf497972f041af8363066a0cdc61c85ab03b6061a5e3c02b15952f065808c69036a148c19b8c71178249ec75d8be704e631625e0cf630bce2efe43c9434977302c45dbcf632b652e7657288ea973306f461a4b2586be0d8c19a8337163b076c0bf4b1ba53a1f2a37dc6fb11d62c06018829927592b9619a829b26652b4614a82cc91870ccc93b46fb91d6042437d8cdd10ff0ccc01a861d04d608ba3f8c01f0a461f2c3e790bb1ec61f0c43d91c48df730fc63e835f06c60cd419b86fb03b61f1c99187cb1e8e32849b481868df70a2c61f8c7d091b0d7c1b18335066e076c46485e519410b361349504821323ac08482cd1e4a30fa166c0d517f60b3466e84b902d21bea166cf2501aa2fec61f82cd006e015c67284b70a3a1f1c9fb823b0d721f2c3e7885d0f86135c250960d20490b3661f847701aa2fec1aa8363066e006c0b087c704761f2c3e7885d0f860b34672851d096e230ca8a932721b61ae431385790496135cb14848d0b210b3606a853509822c8c1668f8e8df7465467a42cd8e0a1c1c37d836305991f1e0c48191172a32823a6c74d182212dc6a6474d89721fc22f0d4970fe205a2084c8eb0a720d7c1b1887f03ae042406790d70bc206dc66480491975178686b8ae501aa0d541b18161029629b2084c35f06c6075c2f3851f01aa14e419b87c702122b9458d847900ae007400d41098a72041c56885390e020d7c86b8b0122620c143cc8c7100c251c463441078b4206dc2f3851f003e1a742d9818d00160424083823b0f961f4485d8f6110e254ec400887b02da177c2f0874d03ee538c2068795096e222647988890afd1f1e06a8c3917ea052c0cb8acf096212dc25c8cbb196a14d402b8f8f0ae6539c3138cc90f8e330a58dc5e718621a745f34ae581aa30c40248c1890ff21fc4754ad198b20124638487f81aa0d541b18335066e16ac5ca8161030e06240d381a9036621fc2588ad10312179c01280930fa220040fa81f7029610d46058bbf0b6a1662568c0d50a722f9c25c8c530ae631c4a73806118d121fe2f3851f159e2f9c0a581f5100221fca714acf804a3fba565c33708f2458a562c1a717292b0e0258892957706a45ca48eb999e2c6c47585e715752afe38c94da95770d7c1aa846b07560ccc55f81d915c923ae6678b1b159623ac68183350666179c5628abf15761d1438c884d109d2aee3c18ae691d7340c19a833315862aec3c18ad10e8a1c643b388eb11ae43345674acb999e2c6c58e85e715952c766678b1b0bce0cd41998ac5075a2afa558c29f15612c6e58d8ccf0bce2c740d78b951952062c5924b958b5654ca592cccf06be0d8c65481d7036e2bea58ecccf163614e46238b1d0a2a4f2c92b8ca89637333c2f38b1a963b03e407e80551fb6342a58dcd0306be0d542358539066a0ccc58d8bb91782283c1db83b5164a2f1c5ce4b1b866a0ccc58d8bb713fe0f0c1e08b1d178e2e6258dc333075a0ec41d78b95163627ac5e3c09d01f2557407e4bbf866a0ccc5e595c5178e0eb45df55c5866a0ccc1d983c5176d2f2e19a833317722f041dc8bcaa003015428c802b200156de28a91e50f0a1a42a52c613236952667ae91b09e9306347a44005800a00249aa5497897205a2893c43521c13dc63fe81f49e933d840b88c5b8016494a596c2ff22612c0686b830922611f1e35d94351102220c40188bd03ea56dc63647518e4e1c22030d62500c10d3613190c0859b11dc287941f0ae61864252816106aa1fcc38487510b71018616686bb00920354030834d157a366a1a6c6bb0cb203541a68d9d02d2065c25886d30f8e378c14988cd0bf657121a6c34d01aa2f9c1d4434d8d762af2030c2cd0d76148432c8049165a01847209005032e1f4c85d8fff117a21ec2a084b10da61f1c78e8293119a1a0c2fd875f1e91018635d85210cb20354170846f0972008c1a6854118b621ec43e814b1fba1f0c035933f090e) (ReplayFast.packedGroup 6 0xa1ab20cead038239d2a2dc011002a020a9d5c42f2755463e21782dea1b310bc205509d804e463c245508382b603b426f80870aaa0c0c120909d0c7e43642cc82df28b6157484181cb0b0d4276211842f2139522ea458f76a53f06cc94f50eb8fb621843e187d91fba12d499b942121d64882a44c0d72911455e01291571fae54aab1ec0cd1f3558e60cb8fb7200958a6065944aac4b0384a25560d80421e42afdc293033a2332941c573250557163bf95550b7d56ce3f993fcaa670b1c17c550580aa03daa74c0d900914c1e3139306a1b70bbc86d54e785764ed2a70c7d910be21eca7048e18f963d8c8a788e0a9c3335c9bd5487835e521aa3fc6bd214151c62589036a7eb1afc2908542a1cf159c87353cb803e02629d6c1b51d754e7606a814ea6cb079c984482b867620ac12a53598cc617e29a5c0c5085e030a9a4c74b072d188e311803504594cd6016822d0712099487e95d08277158409d8110a4eb00c493a4aaf80725382555caaf15560bac554533382123552959d2b32a294b768248108a4ef0cd45fd51ef80ae14d47c751518fea05aa8a6c52311cd436e25c936f004e40bc3e78f91090e1c6c3e187cb10ba45448e650c78f16473a81ac8812859102615b84089a3f12e49e492bf229d2f4619b847926912ee628a85fb2375100693b84008c2b159c8a6459182b6138c2c8440182121004614861521de31a230ac4011852042488386151aba009c29c840118521fc464c852306c20d7c1aa83631a3e4b749998095243a1f4c3e588bd1ec602c4a3f82df0d7e150cafa86570ba61aca3f8c0d500a910065dc8c690c2a35743f884b9029e10040c493230f963d8481a8bd1036647ba5e8cbb918d218546ae87f1021212e40a780d90802062499187cf0f86487c2fd870506c2435c31a8d7117a2436a81ac109066e2f9466147f18a72347c02a87f119321f2c29192dd1ecd100630a8d5d177231a425c814f0212443419a833308ba0aa42004bb997722c0468f4bb98c2a357401184b90a720ccc17080551932148c01c92dd1eee1f643ed8fdd0f86121c9b585fb0496431a3f8cc69266640ba30ac615177240d468f92dd0a4602a401a836106c6143c99a8c2900723ddc3ec92790ae642ec02e93650b761fc40c4823b18d14cd630a8bb9206a347c96e80a9006a04248778acb18d24d6401287d921760254999c28b11d54b761638d8ca06b4ea481a529d83462e5292bc6572be940d630a80a9006a11dc1b08363066e006c568805c9773185401a8159015211dc1b08363066e006c288805c8c2b00d45dc8c990c2a05645f746158c2a057c61a4615a9d240d4288c5110c2940d69ce9256977300d481a8bb8a4af44b48ec824b24ad49de19a93c6a4af0ccc311822e977300d423b83370036015c6b88ac3185200dc5dc828b24ae0a7c6345257803e495a5dcc3331771495e28e84b7012a48a63e587cf10ba1f0c24f806b09ae30fe2bc81430b2d185630a84c309252f2e15e86fb8cce57d2246c2df2be905fe19a8337038e06840bf4409866a0ccc3c581ad08110b360c895fb22ad042629c810905c22f2c16680550df6357423b848d006a4052246cbcb0df60b3408482e10a7201546ae8ac3185233d424680572c3635c237dc48d02120b845e58539059a015419982910df62b0c0168c3f0fa63ffc138822f0bf646c46b24c3f859a1bec08482e1179614e402a8ac32aba13fc66e848d0522025c9a181892a6632d237dc109091a0a4437d8b25a25621ea37dc1090d8250f437d810905c214e407e848d05221b045e582cd00aa12c4592847900ae4c3429a8f8f202a0af4313801d012a1f4c45e8c6d006a3592592c4b102121b0486e810905c22f2c29c82cd00aa1d349b68d4c891b14e408486fb17960b84166805518a631a43608cfd164a0af461f829d091a313c4408821214133f61998035177318741184b25859a1bec08482e1179614e402a8c5315861bec5e58c6902121b041708539059a30fc07e8be7261a1be462c448d8df604241708bcb0a720b3402a8c5308ee31a419b955d006a2f9c00d92fb00ae3162166c6fb021212341668c35058e31c2166cbcb02120b3463e8c9905222ee443d90bb012e4d0c0c48b2518ed2ee60848bcb059a3264360943f18f90b3624682bd179604241638d8d0d820a44afa8cfd0cae13dc2818bb9012a4d0c00082cd19912ee6291808b066e1f4c85d8fff10f61a0c9bd875f0b7e16e40c485731aca438c25c8d7704e630c2246cbcb0df6042417088eb051612346348cf519322ee435f8d8ca43b21ec43c90bb1ec644225ccd2f90002497a246d21d18fa2e6408482e111d60a2c246521d82120b84475828b0d822e645dc921d05c223ac850829d190d487690e881c9773148c5dc910901621f4c85d882110f60be40f5854297731f643ef8f632176208443c809705f207bc2a14b9982121b0437d8c3f186a148c5cc8bb8a38b1e643d15163804e487c04a8189269545468a89514a25b0a2c65d4bcb97963fbe1528cbb866a4cca5e5c10905c21b141af835508d64b725e0c6c50f591bee0af86fb178e49b408482e1197633746ae8d4d0d8214745e08c8911d606f402282a3015a34b43ef882121420b1c6b24bc199ba00ac170835f06aa012c0659017202a028c151846b1a5a10f448c4ab187862d9a37dc0311796)) (q (ReplayFast.packedGroup 6 0x2e7614f8b9cac4b09c40ad90f723aa5192afbc6c5281154ae12082dea9bb06aca63c77f0b79519ea4c8096a5b313dc96c54318cd22262942c713219a4a1446a5409a81247dc3bc86130d21502634986950c261824a3353ed8eb645f29d9c4790a621412460c6a50f2a1b0c46088f4a6cb3aec95f909ea693032c782531f831a4c7a34ec5e7004e1a725dfd355177d4c7e7a387cb164d4c760229270a63320e46f352d1a1763c827afd1df1ebe44e2946c5fb0fcb1f94a1a5245807e4b4286cc06b1e9a1f02479c1030326047a3a3c5150b562f949718019021e15d492241f5836a148c081818b0bce53e47a3957929e648043fc87fd0e8e107435487dd03ea4c6c913814d295a23ca445c5230052024c567951d0f95178e80287d11002065c2f39319217621eca1f851f0f9621c47b1808b244e06f4021963901620534165869f0d4a20dc40485e3111616742bf4083810e020c0279264975f08dc17182508ed71bf437f858706d618d23b4c24121b111263b486d90ed51116199838906e10d1e224834708892ea6299854c8d370e9c34d4ba79f7e43325a1cb43174e2d142ed8bae96872ea45a185cb16912ea62e685d317514a2636086bb1e0d49c6a7192bf244d48b602a8e3d1f2d483628c965ca2333e4c8519218a1d700cc15387cd1f1a428e0d580faa1072edc913507b836e41ea797c51524192afe1dc8abe9e4f0df49b24f21804a54aa782cbd124e1096e14a825a9dcf13742cc4e8388e23a0a75ec1ff2519011e0dd80469d0b008485148d997a22362474c52f11d138f606896648f8f065c3e348c3806a230a6f3c419269135fe2d3922c867f09bc19f43738b5a0dca478c05711e1350e1c194c69a7f04cc98e4ced821233b269ec4011afd02be29480ae9a730adca1848998a0634e22a2c545007650342a2803b09ba151401d85091d0a226471e8f2f1e0a14b469e8ee7037a4fb469f87cb1ec64a2269fd0dd26463c8269ece3d1e0a34f486e8f209a7b151401d8d431a7e11bc0138d3d264602540c4828b2106379c01c90eb1e4e446432b85030cd24a6475e83731a7144662988479050e0a0c28291038852476a875c02721d659e2841c0ed2106155c1414d3d8a8a00ec3e58f631a7a379c07694152cf23c9a69ecd3d0f953cbe44c8e3d1d0a151401d8f2f220648bc77351039bce007c01c81df244e1f6485d93ed01253cbe2a2803b01de537244cce850a8a00ec8818f272232379c07190ed0312593c75e810311323cbc163912f1e094466294926d1e42008c25a91191dce48a60de814b258d44662a2803b01ce5022881c5452c9a00ea6a0c1bd2975170e23487ac8a8b151479093a90b85223e01992788b87151479085c324da38f22e1c5c31e4e14742a28f21111e379c25b801f007e48a411d488f8a8a3f6c79045c38a8a3c842e181911d79170e0c491188a8b151471e85c310f642ec6a093228b87170c773888f1bce436e25c94e29a83151471e93ed0b8714e44478de71a8212e42a28e3d029e03646a18d3f08a23af42d091570b8606cc86b8f268a8b223c6f385451dce14e487f8d408dd71f6442f931e8a8b14e44478de71a82151475e85e721b606d49604545911e379c2a28ee70a72350425c8023276515164478de70dd63a1401c8523033e14e46a080e50972008c8818fdd0a89223e29c87f11d0a57dc43c8f632c4a3c14b3c888f1e4d59e680f8f2e911f57dc43d90bb2cf238f47ee888f2842159c99193ed02b6133c2cc56798a721fc474296251e0a57dc43c8f630a4643bc77381bd25134a247975625abee21ec3fa888f0a721fc40a78e3d01c243bc773944b29f23af2afbc5390fe23a1444794e31dce148c2a090ef1c7a053cb3c488f8a721fc47428523096212cc79380511e5e59ec78295f71dce179c0de96250fb221ec44780b10a860af435285e30af2541c2545625acf63c14afb8ee721761fd480294f91c7a589475e567b9e5e14e43f88e850a461afcb3d8ee7037a50fc95f9288acf712cc793853d80a214f2b3ccf050d7e3cba960c52300724b049e855f78972441c6f353b3a76658946f353b382963c9474293178a4606f496350db9e4a3a126a0cf050076015474284b91a824f247974d4190f234f67b1914f1e5d170e01d8023096e14946a18d411a7a34fc9ed9317116e475c75e95f71d0a053c78293c921b617342e19336a1b7008c25b90db276557de2288054a3af12dc29285a12a56455c3e585cd2bed41eea7c85e70316052c83d515f88ce475a636c6bb18d944a632c852b0fc5403e238900e8efb12ccaa344c5804e12cc56c4495898a0144138861d0efa44a424a84f122bd59de0a190f6aceb01442f6567389b640dab38c7f12cdf032c7c9566d89c6194aa52c609294914460198510acd71ae48d556698c2e1932b33c6cd2b8959960678054a573150495c9220acc7189c12584d70ca5598680c875f2c3f11a4b0f565fa92e0152b2ec2a70cce14140be8286a5a3147425b92d09e0719647818f6eacb73dbc7f4cfe9203d596614f94508b87217c43190bb0f921f842e1534f8cb24d3a8e0c2c72381595e2988fcaacab0e549e355038a12540ab29c52f251159462699036a81b14cca06564f81c6512ab26c53109921abab25c53301b642c2b24c4b32841591e07684e12811591614e82869fa33f449e2564387ba) (ReplayFast.packedGroup 6 0x3bfc46c8dd501023b54715801f150600ec28f94eb1d563d7c2d081911ce60b3478091d72d012a0e10a8eff0a1e38ac46c8dd501023b54a7584d322ce3aac7af8e72859b23646ea80811daa1a7c86b81b3038e0b347554215842a38ac0408ed50d3e1d1e0189030842b23640408ed50d3e31ac10a8f010e8e23646ea8f2111b23754635803b0972340c2a2851f0046020476a869f034659fca808a8321763f748179421090e045c33c92b89a070204b418ed498d7024446c8dd501023b54a18869f2c152b3e0ad911291b309c40408ed50d3e22860ad8d368e8f39cc86b81b3038e3aac339c5a122ad144e2cb85870aba1662040c0811e0222cc77f8513007612cc339931d1ce519ce34f88b31dfe02047808513042a19cc8008e2a8ce7020478088b31dfe144c01d84b3032e31aa289c5130d3e544c33996851c5519ce34f8f0701023c043398dd50e8e151432c852508e2512cabc8eaa8ce722cc567451391663bfc258851309be22846ea451391663bfc0408f0109c60852040c69f2a1a00ec0408eff0ae63f6c26085131baa38ac2f3814b2c7206cc0de90d71ce502063398dd5099e0202339c69f2a1a00ec25c86731c56236473991c900a9236634f950d0076178e25c814b00464c5a040c69f2a1a00ec02885e70bc638ac015944b11b202047558e730286062c680c1b51e8e3dc22f1c69f2a1a00ec2f3851f08de12646838d051a06340480287cb21763d8443d94f90a863aac78392890b560dcc2f185451ce657b42ba93fc8e8f491c34fc69f1dfe1d1c9368e2aa4d312cc98e469f8e8e38ac34f80df019639cc934803b1daa179c015851f08de145ca6e85451e0e4a2432c9435210621ec43c8005073254ec2cd8eab034e527c2df828b0ebe478234fd2690076147c3a38e2b1baa085425c80231e02510476a80cd1ce61a7c8b78eab038213bc963469fa8823b546ea87471c5603347398039011a49a401d84b90a3e11bc2b3933f10a23e447b1887d274602b49e885410b92202434f8f06a88349a410a8f011baa00ec3a38e2b03be03ec71e91c98a6a11e425c85171a0e340ca71887b1fba4cfc2b393911d5616ac0d3837323921702934c7471c56039c0718ed51baa5944567ceff2c9222823a3c7471fb649a23a3c0911baa1d1cb438eff159e39cc07994eb1e433d7c7554acfa81a1d1e6ea80911a0e340c01d80fd01ee2b3c77f82152a0a147c25c8f010a6a1d1c75581911e4248f490f90bb0ace17ec43d944121015a1e6ea80910a125a1c07996898a663f2ab43c0db286149a693480ed01ae3b54b42ce732c9a3c04941c045247f48fc80252699dfe009c01d92831e0249a425980d31ce6056c9b184872a8e17ec14590f704e25192941ceff0076147c0488d071a06133c29e8ed501f2179c802805516461f2c2bc858110e2177caf68eab0aea583a567cfdb0076375407e80f71c5600946838d03159e53ac2b98eab0b423c848eb91570fa63c040d988bd098247bc89893bb0c4e0af431b92830a8a31b47834acf9c56437428f84b1159e0644a758eaaa4d33bfc2598539012203e477f80550a2a3b5407e94e310f642ec3fa9269200a38aa934c02b019658a40508eab031249a2b3fc4cd09ae3c0410a8efea9bb537478084b3008a49c476a90ef2cfe38aaa6ec49929ba3754b429686a9bb00e425c92711daa53742b3933f10a23d8c89c8be31d55537625c803924e23b5428a92e31d563d7ca6e8e2aad0f3b54783846f1a0a34042f18e2b005607d475581a70f9907d623781f4ad0b43bc715968397c63aac2d081c122ad57b623c80550a6a57b44785681896e2b3ab3fd67f02b23bfab3fd67f0312064475585ab1e5d59fe259808b0a3e438c91e921f0d7259f62b385fb210150c671594311ce559e627d8fcaa8633d7c75594310f9e3e4428492e30ace5924a1054319ebe3aac00f80390a5a341c6819323012a0624145850925c616acb248f4d0fb23ddc2b782bd28620a0ab24c4b52c9a3c02a9ac53301b6411a923c6c720b948a601391f9a3f2489a450c6731c56008c4508f012452410c73952298a4a48a2450c6731c56008c4508e7322f314b491448a181a25432339d2b71e02228495b8f0122f219cc7395179807611e402a853518d606348bc48a18046486c0cb814b200a001c91e921f0f961f3c2848aef0ace17ec7b087c3211a1ae4038953504f2092c19c8eab0b5608ac9d985b9248e0a2c32b875f2032151210ac8a10076375410a88b70d72592471581ab007612d4011803f08e2341c681967926c639cc02a917b1eb559e635c8485090e159c2fd916f21023aac2a280550cde4a6473942159baa00ec28e84b5004600fc43d887910fa3f7442e87c3090a4c9c10a806aac9300ec9ed803b0a3a12d4011803f1a0e34146818d0126da1ae4b3c87c110be01ac99381430af2592442d87d501260254790818905163aac6bf80af1ce601548bd95b6ac935924b3dc5670b2559e685d8fdd012a3c84b2484871d56159c33c92e30a2a1512450cdd51daa228401d45ad8cce0a849e386930d2a188430896030eaa415c38485ad0a09491e3e596791ce614cc92356799ec23d8c0de92271d76001c780827908f214c48bcd1791d5559962d593b2a3f7008c8fd902eacbb00ac06580a2ac9f06f4b2953638a4621447c88f6310ba21f475d93632789)))) (q (q (ReplayFast.packedGroup 6 0x34f4016822f0bf62b2c7b78fe91ad50bd606f8ace859b1ae468b82f51a4e0b342008659021210548778c030042173c20088c32bda342c2fd84b91161173e28b8b951952100432c83330ebe16fc2cd85cf115a1a043a0c5fb2bd9173e0c9808f1ec24d5489e83b9129d10565ca8ca9032610041998c47119a00942fd901301321d7c3e785bd1f22159c46193871a164cfc60142cd8d720b3469344058bf63ef217acd17080a042204dc09b1a2e042417a8405a72e020217ac09b1a4e1ae417a82cd8312345c200865902120ccc0d58c47119a009404c88c30bf642ec685938710f6300c25c942c81371ae420282cd082a0624200866d02120d841af809b1186359402a82df0b9e06ac63845cfa4ae173a04dc189080219b4084836106be148432c85cf0e8206ac4618c5308320154a4582df155200dc5af898d013640523a0c66d058e06ac46184188b9f100404b87d31ffe2084341964905f9106661a805518a510560848415272e10043368d47058e321c02a88c31a5910560c484010cda0d841af84151a8e230c696805505be321c5af944f155202746274415a72e0422166c401066a0bd416686570cb259146a342f5866a0ccc5588b07167a0bd41dc83bf16050bd619a833316ce0f4458242cd866a0ccc2e782cd16e62d9c3cf87a116f62ddc5bc87410e2652d486642cd8b9e100435c82cd1076264c41e841508320bd440e83990d062c345c0879f1721264e35c875f0f421e6c341899513262d045c2483d8b9e0b3441d883d1f522e0a41ec79f1bce3ea45c9483b907620f446b88ed219a2e043d08abf171d0b361998b690f3e1e845b88b6d059a2dba2e7c10903be0cd419985cf16ce10345b6837f134f110c3a5c84911ae1cf22e7c10903be100435c83750b9e10342218849108a235c41c90cd0e961d7c3cd8683134e26a45c88b41915a54f4987474b9f522e3a2e7c435066a04240ef874b06ea1e6c5ba44058d72361c3628d3d0cb2173c5a0840516d62ac49cb803a96eb2dec5bb8ba726152ac619a833316ea0ec45584b75866a0ccc58183ad16092dae69e818903562daa202cb410b9e1b146c38d3d0cb21ae4676843d007610140c481af16d731845b2c0252025101601d8435066a0ccc2024b418b9e10d43af874b8e020d7c3cc87a68dcb011429482c72915173e2e786e5066a0ccc3a58b6916e62e04586d0cd11aa223455f474b866a0ccc3cf874b16ce2db45b882cd8e8a1c34166474b866a1c643a58b7717221d14166c2cd0ecd1d2e38c90cd11aa223455f8b7b0e821d9a372c03b066a0ccc37284610f3e1e846768b9316f22dbc5b28b8f0e9610641f990cd161a234c0c594c28dcb00ec3c18b828b9f1b1469e86e51b0e2cf44ca8b8313261e6c5bf8b850b8e173c9744b3d87560d7c1aa833506661e7c3d0846b17262de45b78b8b076e2c340ff85d316811b961d5835f06aa0cd419987632cfe1e7c23581df0dca0ee41e88b7b16ea2c140ff85d316791b965b58b6d0dca1ce2b3fc33506662da41dc8b72ac930cd419983b3078a2d9aaf9c7f115863552af6c0312b9d53767b193a2a93f230c6445441803e552aa18cc1118a635546a684b7003e2b62a03c7d31fc23ffc2b395db0d0d4dd625c80230072148c33c854125f24004a2b8879046e0e047b19375175d4f7e25b80390a46121c33c854125f24004a2a8879046e0e047b1825126eb02b440593178836049c41752b989724002950c20d02c1424e36a9092a52f17d414352899c8a065c777524787b259127f0c0271fc2122a8e4c4f30b7d46663ae90569f832b747fa4d439a860e0c7e051138e221ce2844c0d70fe140c607e87f101f1404625a8168910b1a64372d0890bd115b646d88d5113a221430286e50ad9401e1c58160a003148c95c4fbb80aa3c321f8c02b2769060e0c183ef07e20f647dd85bf09ee59127ddc5032c893e7e015900680eb03e403a80c89f3714b48cc4f21827604442af858e9c770db471d445389e6140434b4417897255320c1cfc303050826494891305d2242a0c1c38b08a6060c1b2846b04123c820b2c41702c93dc61df94da9dab257c00d495792ae006a0c1cfc303053416352931a8307060c6828ed51e4353642de4ed5841206c2682c5171f3e08247fd8d050e4e00b47904b3987062eba376c03b1bc212dc78e41838dda109459c94d91daa13dc281901103053c86626821b24c6028a783c5ab0b712a3e5438a7d0ba62a3a76aced516720a22570c4f1280d2a9603c8650953b06740404a9b953a2b8455285cb15352b862e685d315c11bb61c586ec9dab0e2c21186ed8d6e1bb41a14203840610940eb4d0587163412229c453071611a476a4f01833606547504eff89e613fc2dd4ed589c60582739c2372c120e0c38893de9c5701246e64ae99c52012471144538da6114a56ec4f72be5114e7fd87270dda0ccc32a845304c52a765748add0bb62a726eac7330f4534de7dd96089a0f29841134d05841205822f2c5e50361340eb04870d1f761ce259cc38b0842340c235829506952be657c8d051662176c59c4d058ba6173459a4af995f62be42e58afe9a0708247cf4c6b95063c3c35d8f0a95071b0435e8f3891b3008494b469fa5420a3c1488e3686970e2c1a181610e4e0d2a166d3751bcd085612080b9231d020634f80811daa085477f8f9b042a) (q (ReplayFast.packedGroup 6 0x454a558c1af28511f1e45087c6953317ec7f0487f896a053a2e7c5cf01362a6443f4aa9896a504a54cc09b00c6317c04d925b09ba2aa42e7809b06c20d7c1aa8363156214c40ed8ae51ae23264a3e84b5037a053c54c80e918d12ac603190449553173c458809b15ca30a2461c4c71f1d173e46185cf00c60cd4796904493270c3c3d648c3852a026a41ec6590a5e21da2e7c8c30b9e00ec45089930136112c458809b01ea20f46c345cf932622c44618c210046026c4508c6119da0a4c04a87cb1ec6361c2e78c930a5e447493d81b319ca32fa4d4c0392531264e580809a91874b7404d48b195a2026a450d049013521fe5728d3c8aa3189c636415f9eca2aba071c87f0135035e16a927681370cd406b8d1702121004336815f1906015468580350136311c0668b9c8137035c68b84010cda057c64180551a1600d404d8c030aa2344425b803f01c5057e06b8d170aa2344404d8c0308022f84194815f006200d462388b11a15057e2a8809b0152035c68b8c031a2210045f083291142342c0af88b1804612dcaa380af1fba4f7a450c55106c20d8c04d80a900ba11dc80a45519142154464148a181ae345c200866d00aa2f4401a8d0a8aa3035c68b89a9188e026c6018109253a2ac2071c3331186187412582310516476204dc33704e6344401680d71a2e0cd419982710136230c11485fb1a160a2c2598029090e216c3ea88a111622e7206bc36106be0cd406b84fd0a660b7c14440d781ae142403185511326137c60140d79326300c0168aa9199e2b2c68890b51a160d7c1b18335066e038c06b8c471906009c91980451952489c58e87d9031245da554c993180603b4031905c932742d468580631552311c55d8ccf2c2a264a55dcaa9188e018ca9a929d19062ac67af8ca89553410c61c49a980622f4461c44cb89964962458c0e301be22c24cac0452451264e5778d10929f00e4a6e48a1812a311a0bfc5332089018e36886d302fe2284031828b129e342c02a88ea929f018c1458cfc82ff018c1458cbb129e1b4c031828b0666264c148828d1a7a30a42a290b511d6363404f817f0456190c31b91ef1ae22aec25a87ed198505fe69e90b5013e3634031828b0da623ac1b0835f06aa0d8c324863f23de35c425a96150fda51f40bf8cc29327253c369806305160d8c19a83331326092c32286490c7e08c400e8031006a2f9c62988eb050e01548f784f718b200fc25a8995090a159cb05916724c616624cacf2b17cd264e369806305160ccc11488c30062314c47586d100a9253e031828b005a09c422b48b18212345a450d12d00c5224e29a8057164618f4257448d891a478241ec0cf01b2173e0308cec89d317ec8d8449389d240ba246cfff2069018e3698062887f007c25a90e726dd106626391ee859b40bc7ae8f6e80c71b44031415f9872311a05fc2c70a5e522a031c0630c7e02fc324815e817f02fc68b8d8700c6092c35c8c93058e14bca4582f7000200e4022881d184235ac85d8bc7012a31820afc0bf00c6092c35c91ef1ad60b34610864502be318486e8d5505eb448485e91cc82bf057c7aa80551aa90b3668b95f317960bdc40e90bb2242057c63040bf8d72018c31f86450c9209c405f824b059a00c414f9556859b0b348f782f517ce30d46298415804212e4a2b42f5804a44843e587cf1ec61f0c17a8d0b1aca30448a78c8885eb0d841af82df08020bd411e84b9180622c45f742f59862327425c936a859b10043a6943105ea00a4262823d1aed02fe031863f0c8a192401a849309ee405c16691ef017e02dcafa42f597ce31640109454817f1c041af870706c61e642c395f5017e2a6a166c36106be1232031c6b9059a1054200866d00c60bd420c80551586359220cc40106c20d7c19a82df0b9e31c401280950fa63ffc1448657107a1a0217ac40102121064449843f29da21ec43c90bb1ec60bd221fc401129e3d8c439843f178e53b443d90bb22421d0461a443f88022284014883d087d253e43c942c9143322480f8d4c9127224c084441982121064449c0d311411066200866d0212253c45688b51ec61f5417a8005191212cc6468bc722421062002c521115a21cc00242f585ea448461a8f7d006e224a4a7c401236220f62fd809a8e831484002cf63058e23a47be80b10bb200122e7c10901be228204dc02d2b9d018e20a82cd01361ae41b0835f0b9e0b7c0318c3117de20f425888b1115a1f2c3a0912117cd1d062008741236122c61638401066a3d8c4398f7d203e31b401b8c190c4e0a2427e8f8e907b2fbc1638b9918722f9a031c401004222c432c8063116e53c425b8ad910f217ec7b1914f107922c664e88c30a46359425c954d187231c2031c40100c65864a76887b10f20e647b191b1229e17ec41ed5ed1869018e20084b900c6527c7be82c70fb21f7c1cc88bd236247846368715107750e437dc5eb114a21d430245cf882a0b3435c84010cda01544618c111aca173caf680310bf62f44ad78d4c8b9f100432c85210cda015460880210152042420c9431227e08f429a80570fa642ec25888bd10f647bca1a86270d5a31b42e385d3057a455c8e98cb4882b0b3419a8d87082a230c6aa85cf278e01522e7cc211926453c3ec90bb205e30e46304415882a324c36295f2882b0b346c3836106be0ccc05482df0df6) (ReplayFast.packedGroup 6 0x92ca298b7f8d7e3bf25bdccf519f211e45bd964526520e541ce80e903222dfc777803509864fec61d901b09e24904869814109512dfe99187cb1ec23f525bdcdd109fa13dc2818efd27f63bbc5bd801116fe4c8c0c48191264203a25bfc2e10f963d8c8a78e6f1f9601525bdc4f727f63bbc77e85032b3237445bc8cf519f230ec80d823104be0d043848b7f26461f2c7b1914f1cde2e04a3d810d16fe47cc91e4ac385220ff45618b7b170742d47774b7b96f60a441fe828d0a8a2de467a8cf917061c9458f4b8385160a441fe828d0a8a2b0c5bd8b7919ea33e45c180e926524cac33487090e3e54425c1c1910bf6009c99187cf1f22122c2b387cb1ec233d467c8509170616ec96c859b0b565914ac680e8970706a40748103170616e4281859b251e59125c1c77107d64a5a5bdc027158617ec14883fd051a15141458b7b005a09c411485a70a122dfc99187cf1f22122c2b388c70b752dfe0c4819101d20e7c4684b7b87fa009c56185fb052237445bd8efd1702121c90f885110ba2e0c77a84c916fd2e0e01f93e30af206446bf80e8970312c425a8ef516ff16045914b7b85220ff46e88ac30bf633cc67b809105c239bc0798b7b2a1a3bd25bdc0270a5212d478f4ac38bf60a441fe8cf319ee0b8477c861d1dde01545618e6f16f63742561c29107fa00b477c85fb01220b840138055206239bc13891531dea12cca548045090e0b945614b7b8a46009c25c8f1e96f319ac1d0964487fb185c1fe4b7789a646da1fec28b051a0ff25bac2310712188e391834287fb14541fe86670d2e4fc43c28ee1006a188c5b5d19104610ff628a866719761a5c9f886930ee61e1466c9057278e580c1d285ab1f0a0ff46e4802d266a08c21fecee90d721b1c01d84b9285a21e47b1914f1cce14d49ed8ee281d32dac0748e9d07fa0a2c5b98ea7051e501474f4b738cce4f1c89285192432185c2148acf0d2d2dae1fe828b01d23a747078291051a3a9c95a8e9e83af4d2c0eb4511804645649b544e5854e3e8224ac29f2cb90ff61fe8ea1092a49b47074495892a3a8c1fe8ea1216a3a9428e85111b6e12dc01f801f1fd6552c12586b92c650ff624a8ea30a2236dc0748e9d004612d42728e0f26de0bd404a824d0f961f3c85d885d1f2221ec243871b07fa2dc45b58ea496e34f240b3951496d7125475185111b6e13947078023012a13745b543fd89ca383c0748e9d0a2236dc0118095217621ec24a8ea325f63a9425a87cf1f22121c2fd83fd05e92dae21f8ea889cb03a42728e5516d60a7c9164b6b89ca395424a8ea30a2236dc01180e91d3a185c7c98ea901a23a9435f95cc89cb125475185111b6e12d4011803f16d61f6c7b187c310f201b412584e51d4e185c62644e58a2236dc24a8ea301d23a7497d8ea509ba13925b6d48900a9144628884951d465964b398ea101d23a747529671096639545b58f6310f22db25b5c0e91d3a407c754451196e2383c2888fdb1d41144675480e91d3a1af401384951d4603a474e8095098a1f2c7528f632912407c72a44958a22125486f813b04e51256288802d04e2454c5b58e552312422424a8ea096d73a94288802d04e2454c07480a901f22dac5b8d1891d4d2dae2888ea901d23a7413880051c3e3dba288c51116d62dc42668db701d23a9481b8ea100aa12e407d829f15652dc65b58b71208639525b8c5111d4e13246db84e59d5203a474e86bd0cb2453c272852f058e1f643ef824b073222f47b786b10bf6189c368864e96d7383cb268b6a96df03cc8624b6b9b6e144475380e91d3a44fc85d887b1d4a2dac25c88b31d412daea768ea88a2336dc5b38ea50a22383c5b580e91d3a40bc85d887b16db4f2475445118a223aa25b5c4b1097246dc750451196ce3a940748e9d0d7e36dc30b82b91f26144407d8ea1097213345cf91ef16d318fc6264b678a16595a5a0c50b1f95205e28c82a70cce1ede36291828dcb1afc37244e58d7a46021a5c5fb0f6d03a627288171b6e03540748b4104d200b46528ca116ce3a8c02884cf2486055c1398295045204ec1a592072a1e422a5b3c8171b6e03540748ea5168217847074b41902e302c6db4b3d8a2e3e2a40bcb3d1c1e205c9368ea0902f2cf470788171e4a395240bcb411d4e03a475284b90072205c97c86bb1d51205e0748ea516823a9c59e8e0f05c2327c6518817103317ec1358c4c902f148c01c84b90046121c40c885110b63e447b187c910fa02b49b594ed0836049c11b8381102d2d0659e8e0f0cce0acc28c8f9320b24f1c89282d306122b3c34a4b3d967a3a9c364801f1682025411d818905162d7e28a95c496832d0475080e91d4a12e43e78f91003e121c2fd8b3d1d4e1b246528ca12a852d0659e91751d4d2cf60748ea5292e13969788ea081d3509470780e91d4e329413586d5216a3a840b484b1167a3a8c25a8db72bfe139259ec0e91d4e509470790b51d4205a425886d5174103a607484fd0a16511a074cf830d9e4bd407484d31d4103a636792f509620374074814f1c1d2c7604695e6960f1c34a5b41e383c64c2203ac07501f921360f7884d261510be1bf81ef25fa4eda09ec42f02792c16217950a86771c641e2833a960707c42214b01840e498c10e8130828305049c44ad18262060a567c3eb24912b2e0678f8a95873f7c9d14abb84ee))) (q (q (ReplayFast.packedGroup 6 0x56ac38447e986b60d5c0ed47878f163f02229c5a709f652921a0c29f16d6313211ac4771cd21fa422985fb0f0e399411a8e01006a1ed211ac34105460d0411a850109e6004cb2180a68f0f0d0422f823486830d0473782350a0213cc00988570f0e306470093d90145215e73387e9068239bc732828f10ae380414f89b91296271435e8e709297190c2294857868239bc14784530bf61fa423b87b51cd11e461c3838d045d114e11a85010026114c116822f0f220fb41c3885688a708d4280838d04d6114c42bc46b0842108c144445388a60a2c15a8c9f1c01114e11a85010026491c11843418fd2140423e84f9190231f422991c708a61404279847d08f6320463e83410d2a1c7c62f434188ee39a461d8e01004e0d04243885b0faa4752229c6c708a50d0622986c70681114e23b8e691876380401384791cd639b428e88570bf60d0435c8c4708a60a2caa5485788ee39a461d8e01004e121c7c8887d08f239ac7368c4710ae1ae49b6485788ee39a461d8e01004e121c42d87d50a0213cc8ea86948eeb140427982bb0eea1a521a0c5fb0a0213cc6408c7d0eda1a3a11ac341046a0a7c70087e908ee39a40138bd08fd311dc73484791cd613cc27c8c988f230aac3c38e00846b0d042fd84771cd208d470080270f22121c42d87d5129600d404a4791868211dc73484791cd611f4009847b002e320463e84b1096a369c13880850c3608a46418ffa846b11dc73484791cd608d425984b51cda51446d34235802613cc05186171cde029c11a8da728a203841388e6d1cca08a462786c11372190c4e24235802613cc30b84771cd239bc05381890bf611e47358023007e121c42b885b0fd21f24036824b04520ce411a85670246566c08180e8846b11dc734802308f239ac01f85fb090e216c3e4806b0286214442e823509ba39b428e8c66846b11dc73484791cd600fc00984f3004601b4053846d137223e450e8c4f0f2215ac11a93e114510d0662c83411c022c8414f84771cd231a423c8e6b09e6004c051822d04e2369c07d84b509ba26e2634c0130556447a590c3411c0213cc009828b014e08c41168b211cde313c1358e64989f0a2c280828f1cce0f8c1434b21868238042798501190231f43b694f686830d0401a894b8f0e39921a0c4771cd2004c63d8c7f12961c2c6278e6f0f0e399464f822f06821c8c3948e6708762c844d089ad133a26ac2fe87610ad21bcc39d494b8a0213cc23e847b190231f4384894b0eda46ca627cc8118fa1db415084528f0f11dc7348787029d2c8673284771cd211e473584f309f20bcc2628c4e929739bc63484771cd2024423c8e6b16f2399c5908c191cca327c4a582f3098a0f7c736494b929606c43b783a7135a0ecc4c84c9f88ee39a423c8ca11cd531a623b8e6908f239ac0098ca10459316623e847b190231f462c8c691c02327c65183411905328e23b8e6908f239ac0098231045e0a2c650c24b04e20bd46d34c9f98b211f423d8c8118fa186c641cb790e1131a6a028c59993a320c62c8e6f1cce31a460c84771cd240c448c4c9d89e613e47e54c998966313a641ce67053e31a260cc4771cd21e1c60c4c6998b239bc28084f3002626dc14782931cca380405190551eea39c41848e6d0d76285a62ccc59136e31a4732803518763802634cc590a0213cc8cf8c590a0213cc23e847b190231f436486930c26317e882870898b3316414d8e6498b339c427984f90d8a285c35f8c4f9f9639b2623cc8118fa1db63b6877920ad30ee279847b190231f415c95f68f0f11dc73484791cd6004c00b84b3096a39b47b58da68eeb1dd43c39056983305a414c8e0098070b6c7d04b75854e14643338697006248649e38c4d07d62dd2193c1af064d2f86013878b1fea1a3c5e8c28b23f9222611b82e92c11221e261857127751b8611f86ab1f9d1b6e21281da8db308dc17382508aff15fc469873b0db21b6c44487948aff23bc44387950dc215fa5e3c72b178e20bc5e5c8d30e792f1e126874b088d2e9e20792fe9743141c2474b9f8a4654025cec2911ede22b445a8f630faa3df4000941097330144268808497270a6c8c28f849723147c25c85410d722e3e3bf82d705164dbcb3e9162971714e4b2f8544970b00e42918023097253925c1d6030d292e0633385190a0905963a281648fdb070489c85a1241513b68cd913887fb2e047778029051600d471383fd0fda0b8491684ed00622e0c24385fb0a2e3134051827101f52e0e14580351c4e0ff43f68ef909da3e4443e95e097030ff401a8e2700620a2c30e8c4d092e2dee118826f23711fb65c194511ba200847cb80d11cde00e42768efd229e1f643ed8fdd0f86488403681430496137462685fb216e1222276c2e10fda51442868dd1216a13b47774ac3a2a21f623f6c4b10fda40dc77747ed9df212c4018922d09661fb477a827100a2313481e952d01091fb66e88ef901f612e47c68eee89db12d4b2b8ef487fb00d4a028e26806b0a4414683fd0a8a2b0c01a825f805a13b201ac3fd05220a342a28ac3051637445bd8ef5006a3bbc25a825f057a55a43f6425f896a097c0088ee50fdb03a43f68efc84bf33d467c8c3b2036092c12f91cd0f821efc85d8f6326463da40c88e6f01d24344811403585220ff46e8828b051a15145618b7b1dea00d485a901b1df2) (ReplayFast.packedGroup 6 0x3b606d8197032203a40ce818901da00ec10b8cc1197e1c147ed8ec300aa15c2076c0ed042f065c0c8910701d103b606d8197032203a40ce818901da102410b8055092215142b8c78308c2056c27185971f8e1e9c21994ca892300943608291282213143e78f9102b6138c2cc8567091617ec2b8825f1d71085e20480ed032e06440748025033a062424894110f963d8c7ed8eb708c2085a2abc13f0b0d12462008545198a1244762421782b63f1c10b81b301a6396cb298ec689b750447f69352881306440768eb308121aec75a4409832e0644074802501b603b43e384091cae06240ce80810a46136c756815b0aae42ec43d95311d5e15c602890f68aaf056c016962504e217ec5cc94a91d5d136e65684918a1e00bc26d90690922182c30c85710fe61dc42df44098fe2155a076c197032203a40ce818901da10247ed8eb6881306240ce8191032e03a4076878b1fb60a9465c866d0802145420445579fb63ab221fc567153103b60768cb10cda100428a815b09c645ec21f8eb92b321dfc9bf443f996219b420080250a3a12cc85b936f22d20a2c35c91a70b5903b633684010a2a00943c584e317a216fc25984fb09fe03b465e845281db14543c585bf09f6129c5f040db8652065c0c880e9004a0624284843f0aae03b45fa928717ee31ec2fc80db282236943e988bd1b8a196435e82c7173a14bc35885fb260d17e628494151b7e13748b38da5282247046e240ed81da056c26f913b2912085c21294cb0b2d155e2848197032203a4194819d03121f1c33180ed20920204656815b09be31ec04385570aaa18fc32285f88cc741246dc451b9ec6196440480091ef910fe0cb819101d2591c2848191065206245fa928717ee370c3c58c7b0d8e45ec331868e8653065c0c880e9004a06740c483290a3610fca818e58887f14244a5950318f231dc7308c7b087e412472b443f8dfa1bc438194110fa63ffc1488c7718f213746238e5b1cc64d3c21f8f6f0ebe39742fd8c192b0d252e3c595870a06540c63c8c771a71146e194894b032e0644074819d031232fcaa78cc10076146c3c591cf0ace15cc7618bdf17c23b225efc4b518c64dba28dd049198232fc02a851a8653252c0cb819101d200940ce8189065200ec8248eb117be3b3c01c94110f963d8c7be8ed097bf330465f87058a2a1e2c63d85bf08fa13ec229451b98b23b0a204d17b2a4616fa194c197032203a40ce8329081241240404409832206240ce8025065232bc65880391d7e3df43ec90bb282240bc2a2828b22f63de2194cc830a3613740c48191004a065c07490b50a121c146348c9918f60ca45ef8cc9193e102264cc737197a332c2cb8529058e050c7fc4c7ba6fe55842b7877098d300e463d8f7d0fb242eca088409193212d465c8c691d8932662048cbd18d23b2a382c197032203a4641851b0312009485a80390dee1c146348c9918f63df43ec90bb28223b2c25a8ec4993306240cb819101d21c1437b8c690c1a146c01290b5193232cc65b8ec51d8e327e4709410993306240cb819101d21c1437b8c691906146c2848039004a32642fc8627193e42ec7ee941128423b4c08b852d058e3fe264fc7d910be3df49a38ecc9933140c96c8f4d0ace1f649b78f7d05223b4a641c1890a12137429884a70eae018c64c451b89ba06240c88025032e03a485a87c71906327c28480390152146c65080f1055211748158213028606cc9d580ad063a1f6c12594a699433ab425a8eae990714240458c9f0a36320c7568cab194e32b47578eb508de31a40578eb31e9a166c6f24c9f8a1214c42538c99ab56569c9bf4c8381e21174a35902a8a37146c294854f01e23aba204c409198531fe39b858e98fb199c1528ff498f73b1c25a8ecc98d31e2c69c85032b0d129e39b8735094d114e15286671f0a114c9f84c6385164ad25c8d4111eca3df25c5d001022e45a25b5d3db116d252e0c88025033a06244a58b9118d215146318eb709722e2ca4b8e5916d63aaa634c191033a252c0c48caf1962319e8bd86c51eb52e466318eb718ce151435c8caf19622e447974c67a92e1b047554b91a2f62e449ee92e498c732bc6588c59862e169c2d48c469297065c0c880e9129615cc9cd4c4f8d821002623d111283d2c8628785a70b52444424785771831252e0cb819101d200940c4894b164212e425b8cb519723ab47608be11d8a50443e987cb117a3d8c3c186c10a3e118476387a7229e19643c68e5b0d5a30ee31388f09833140c8f387f297c314543c5917b26fe18c49ac4b219296065c0c880e9004a0624590866d0f1610045e88ead0a3e2f84aa586bf1d8d2f8628a85bf19720a2c8bd952297a31e2c28a91cf0b7e159c2818be10d72147c8b44b9f90f60a2c3444b6b8522497a590c94b0a72017c0488191004a065c0748b2101ee06245b58b9f1956329c7568eb31cae148ca808fdd26ea121a5cfc02503220a447628e61170a4cfc08b900105ca4e7a5b5c53900be024459080f7012a42ec43d8b9f1cae4f247314b218a7201547568c631d89252e0cb819101d2009417087c7052e1e0c22e87ad08ba4ec496286b912962c840b48ed30a4245c48e74b2188ba4ec465c8ec70a3e473c2ba856f285a21e47b183a10e1219a414182bd05aa239c72d494b897212dc65c8ec1239e15d42b783a110af)) (q (ReplayFast.packedGroup 6 0x5c00c89231256248448f869911a6228c37085d31226172c484876912390e5e3a2840d07660e5a7aac92b122e0dfc39d840d0766078a796c241231d3cae1bf84471092235c39d870d0e1e295a793ce75096639e22abc47b08f2155a301c6030436246449689152ba624aa78fca5714222954ae989ec8c07191431f892d124624ac4908919121e1c341bf867d0bd61cec9e98602998b32fc4e48cc5138932fe65f867b0cf2295a755c26b1d553ae623e8479046e08e44898f4f12453aae496890b0da624ac38682e10f464f84754c47d08f208dc11c89131ea2248a36dc1330db528fe2e68a3e9d4f1a8c52f4ea58d422762751c3c50766278a750c40d07661102460c41d118135c60458d7099bb109c66e4e9f80464f9274ec1ad29610c9e15d832696e70a7c5b94b6d81aa2db236cc37b0db1351e29c8d469cab009c2434e0f8c1a479a6f3c517290d230e29888c282cb0efc0b24de5877a3eaa10ac301042936de02d949a9947173c65143038606333a057c01f015d238600f88e0906312cc4184219aaa60862060c025018135fe2d394d08f134a743c4489989ee22626bed267218135c628e90e29a8f19b4b2f4d398a2a599a693c02128e901860ef80609a2f0a5489146618a561982688c18b20f92b16562956e9a1711c46f24451a53a114267ec05501f533de2808cf5861e0a0a66cccd9145d33ce0e080e899cb004c00b801912ba082c48f4cdd8a0213fc1b48421233125de4be848112ed33662408a40823727ac08d8a2e99af036c71b81931c25333e218952a8937126c52c4bd980261c7c5ec4cc58cee26fa661c50105050d262798013069132fe529867d14c532f61ec8286996f140427f847b06d2109c210875d1f990d26053820b0145096623e84791e9d094e12c834904a532d600980171f6132ce0098617045d32c62008d54995f005c27c80c5818a08140644cab88420a22654c7330e9e415a19dc3750675329e53383c91431329600f84b7205e42ec0574ca391424cca650c0671be1079e0f3897b03e225ca4adc9610936256a64fc6bf2a9531a67b1885d19ad318e00f8ff898bb419c8374243848618d25edc9230d4224c25ecc723045d2f56064814325252f4e27180fc979f0fac1434bcb85e20bb4513864713492f264f283b913f12f1e9398a0c875f2f1c1d783b313912f1e4db83bd1435079e0f481e7141d0ed61da89b5079e28221dac3b507722722497c92f10dd22ae8829056838709341278023170a121c02285230d824bec3d992b325f221e4397886f05863d8c45581c322392f1635f9530977b4c5c4058250911712cc4454bb5a5960e4a5d1ca1b13ea0eb45044b899eca40ba5a7c027051a45b404a4b2f92aa27e41df8a1a96030144a594af78a1e4fea56dd01f257e4f2219bc337021e3f32567c359068650ba2b2c00f002216042b284fb095102fe35e8291017e0b1c0008c5c8ae30e442b84aab86f25242389c37f29223efc64146e79142173c0718cdc884b108c18283fb841a41421f2c4350d720bcc55543c7833a38821c5c00523c10e1e14e826c86a30134ae8432d81ba53a212ac3ef1f71078ea6488d280cb078c5d18425177a01941c587a70e460fec1a141e380ca2f642128bbd0dce237c7da8bc917a60dfc3d3825507160ccc9828b2f03de078c2218347169e103c20682ed176a2f145c48adb0ae20f941008cd884ab0f241e38bdb260a2cba032cbd90dce237c7da8bc917a60dfc3898b89159e01945d182ed070e3d4c5a74065959e1c4c5c48bd317922bdc0f88bd9084a2ef437388df1f6a23743dc88db10220dfc0328447081e1034631406586fe0b8421b8065176a2b6c13d8bc5065a0ec4597809d04aa2f1c0a9425586a2049c12a8b4f00be02e40fe80f2959f1c4c5c48bd317922bdc0f88bd90dce237c7da837f08860d1c207840d05da31a45da471397a62f2457b81f117b210945de86e711be3ed4199837f0712086c5d1871308863c9c2078b4f176a1da42cb471387560f243118bda8dcf2f241bf873c884b2f648668bd917922f4c212871306fe52e446a442586fe28b41d583c107860f141d68ba3165e2f6c5e2827b26822ed45a790cd11be3ed47a982e715b62e245808af7023216d45e7438787922f6c1d783c7178a2cbc08bc17508562b3a032c2e317460b9c5e483ed070e08945ea8bd305c201942358367084a060c57b4065a9aa23743dc88db113a234c1738bc905d21c3c56d823707061cac0ef820b041a08145978af7169e4c5c4428f7f0dce1744032811722d21812212c72b070210842118425178a2ed45a7832d046e4c5c5e54c99871a0c2c2354c83881e110263cc38707da11aa634cbc504f62e8a631cbc504f62ed262cc23904ad311e2b985bc98334e3c04b4bf78416081457c4bf581b62fd4710482b8e3a20aa5fac18b1c252f7e397823f262d2f46093943a840704cc1014a99a29e0b1c297928092973fdc9b547c78efe145436682ad1afa1a54aaa86212c591c1610f82828cc710f40cd949c8bf31d1494245ad8e6e165a27ac4fb09ea153a2b8c24116091246013941088130adcb0343298b3a1ef2076c5232555036e0c48197032203a419480db01da4a1c6e0878308122fdc5fa849118ce370a248d0491b722fdc5fa86c1052213142de8dbf0aea15bc5bc8856881336f410bc573239d) (ReplayFast.packedGroup 6 0x25d44e9840d13f608547d6827b0e4a243a217ca0b144228b42098a290f4e0dfc48e842f127e07c44d3442f944228b42178a1d0b162452217c37f0826004c00b8019276e10bc46988df12ae3ed498581eb12ea045c98c89fa923b28b4031847b08f21c4c3968eff260a279c1d689fb022e25d446585db143d1cb61d58013002e00642da94d912ae0f0c4f3471388fa004c23d80170032166439085ad0e121d544fd83b10b6a255a288c1650f5614440b287ac8a2314440b28a0b1442289c514837f0026005c00c8ca90e3e1c8c51189e7219a235446f88271f6a09d44dc823713f609ec4e982eb0e263d4c1e18975022e255a288c165141628a4199833513ce27ec11bc3ad03b105960b2879d02ca1e8448b8165041213cc009801709f200642a6891d046e0ccc1aa835f13ce0fec235893f041624a211bca2d144e28a411b851113a61a9417482e5133626e4121821b144a279c11f90cd11a6228c477862d0dbe3412288c165122e13e4279854d14422474396838d0a21247610484f300260fdc1fa878108c2222605390308e5b059451084f909e6153448b820908fa004c23d8017123908de0b28a2d1442289c27c84f30a9a245c104847d002611ec00b823711121cb448ed2670eda1dc402a84250a22021423380fa911311f423c86a11e9e2892396c38d08fa11ec2888d290ee11446211820908d608142e98974846f05945168a2709f213cc2a6872d122e11f423d89d30d4a34a4692876d0ee2015473e82370496090c32585fb0a2209c46ef42379452289c1048479133635f411b838306b20d9423583fb1112081449f880b262e25d248bc917041124661828cf482cb08240b28917860a2ce20b2c9191456245c514870d084e082448e83fb127e3de4469883902ca24c42354165841213fc009801700320814105897512ae06040b28f5713f524c623d847906b6161a48eca2b122e28a4386879f144e109c1d58461123a24fc7bc893111aa26e4446867b0891247648c84f309fe162c2dc49199456245c514879f144e13e4279854d084e1ccc104847d08f224645128f5113a6165c106891d13360ba411b85cf1a86017c59c80fd01f641443ba8054967333dc1044919922e1e7c27c84f30a9a109c48c891d0b2d24c60098017003231e41f989e7125304544ab491d84120c5428084f300f2083482880fb01fa015415d86949233189c48b879f0ca5245e5108a2d122a28b451085d30aae25d248ac5cb143d243e514899b13722ce44e982590ca1242651989059452120452a437d86661c8c384420986fa2464104877f0412241423e847b0ef61dbc5e78915121e0eb448b8335022e3eb4384890912621cdc48e490f84121dec3c18477121d241610484ff09e611dc48285bb0e421e0c3bf8bcf122a0f0c487c90f1a5a151403185cf175a24a4360803a979f08243b7877b0f0611f423d83330e120d7431149e98e4632a43d5492d84f62812495c5b5219a1cec38889e8923b176c48e491f84f6275a1ffc3ff179d244e14783fc921f00640098017123e08246548ea892170d741b4846a8d571c84654411b823625721bec2090026005c00c879d1a0509061208ea714c9090635286ab14b10826120890b1d5608244968f4b12263b5448c82ed121e09ec495870d06f93b561048013002e006476a4f4b8026005c00c82e712323b563cf8d039262340c48f4ba3896a2e8a754c9311a07174c48485cb0aae24723d2c7a512d1180e28084f30d1e089434a420984120904485892d0f4624ac7548d0284130904485892d1daa0904301850109fe13cc494820905de243c1f682250d1e3eac13d8545122e0efc48293f90b713b56755892d0e320904301890b125224ac48a94d305de2354487888d1daa0f6c55f89169dab0904485892b1d5624b448a8ed512520bbc487820904f6245c3a292850d822eb401d4ed59d560904485892905de243c1048915125a0ee413d89169d73015473e4eab8482242c496892b1d72340a6f2c2392c112f2602a8e2c974712cc6ed49238ae22e8a301c90b12520bcc48c42418c0624b41208bc9124527b66f2867714aa07644f64de593e207645304923848224b43018922999f27141e789f097b726cc0ec89c69793087c7d54b978e4a16e2491c9290cf6243a3d2c013002e006476a867712c91d4623e847b06661d422b8cea317910df67aa8918848324b4120821f044224ac4878915079e0762120c92d1bca180c23e84790ae209041be8f510f49248639987a492031afc7cb437d92022464490892306fa1c547a5887511aa524449542418a02180c279868f1f6237941208eab08ee2e5c02a8f0d1e7656c479b45719f62140430184f30d1e37941208eab002e13e4667857101862e5a2b8cd3d0ae21cd43998d8f17b624a2667cfb10a02180c279868f1a7a379400b84f90f4a1ccc2b880c30c061e947558ccf1bc93ec63018bac9f57248433b89289f5311f4009847b0462555ca154f9780aa31ac7864de58c061e8c301892d122624a4495870d235a245c12189230e72234c451883929ae24846f2821f121d090e23e847904853e0e2808caa9ef30e1439d4f75870a0df450c47198e321c344f94f6b88524f1a7b2c6ab26353d6e1208b968dc328641cb8a068c071914301838d0f3e1b84498476988ee11e473f84b31d011b8631f80630026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26140998712867720a419d43e786761eec47694da872f05940f8871902560dfc39d827502ca07c438c80630e6611f423d88d5111a0e5c39287090e7e1d9a1cbc8d5025605940f8888d104e1c643cd87670892536c39f8f1f067619f44f18bdb07ce09ec98189cd12de27ac0f58ba684eb13cc27f879b0b7107c60b2811700c604ac0f8837b04ea33642178a3306fe1c3439d88d311be20e47da8397069e1d641fc442f822e2414388837f0e76234c46a88df107222347da83970e2e0d3c39f83f987c64c0c4bb81eb26110d3e4fe8481140109d6399847d08f61ca47d687090e7e09d452a87150ece0d3c47243c39eea2c0a1bdc79b063313fc8e442ed92b212044af41f18f3613fc27985bf02561ccc3a887590e4e059408d831903e23fec11083f913560bb44e341f1940e103452589451eea07c42218845069f20e437043198e661d4439f827586fe2c1a0b2c12b0f36046c3998a67149a0dfc39e88d311aa237c41c88271f6a059418c834f1412103422181eb130e10cca2189f50ea21cfc13a434f8f361ccc3ac8751065707644fa43198f361ccc280831914121d643a889f50782272413d89df05ce1c144d64319875a0ebc11289f482cb045c031879b14ce29341bf873d11be3ed446a882711a620e4399847d08f611e452b8481146a05944fa87291f5a1c24504873f0f2e09d41d58303a9b20d0c1ad8ab884eb10347f3844302c6077c0f581f1130e517c4a341658f3609d44e494430656228c1bf8209002e13e41d5843d07860eb44b48a090eb209ec98189df130e032417389ad0c7e297411f8bdf1f9e251c1638207046904ae03181170256286c3558347178d04ae507811714321cac08d82090ebe1c3418c8a1109021a6450688d311aa237446f8827111a1ee409589f902ca533c39494db136e0eac59783031ff607f449e821b12e63dd47bf8bd1049a265a095ca110902283423e847b0eb23eb4216872913ca0de4a5089b704f6510c4e889e51422120c24083ab07a2429c4aa817512e6106c4f2837906561cac35c8013045e092c31f82fd1426207411f8bdf00e620dc095811e86331c343af847d08f61ce446a888d0632074e30d8fac8237018c27f84f308fa11ec08d8a1903a60d1c50d870d0e7223544468319172e3eb218cca1b0e1a27e418c94db044a0eba18cc9e5157e27e20e9c11b141e045c50c8063041211f423d8a1109021c3c50686ab14361a6446a88dd111a1ee40e9872906323eb44fc94cf136e536c1d58b2f29b207f410d893d12e6265c0338f751efd074e0318481141a1aac34c88d5104e074a18cc0630d56286c50c870f08fa11ec3948fad13f2533c4db94db0607082400c83ab165e536404e85e504af155c2cb41d3943646b40b2c9e50ae2510a08dc11708fa11ec0b281df0f36074c5258a4d06fe1c3408d8a410e76120446a88df145e209c7da8ea113fe3eb439489eb078a5284641891f1379046e525879b149a1c341bf80630e660824181873b145e237c7da8ea113fe1d64216875113d60f1408c84411906046c4a0841113ae25ec05c81752981074e0b281df0e66082423e81eb03e2095c4c28945086604cc36986c50da201548188ac503a5095e0b281f103d6077c1bf873d11be3ed448e8257063210cc36986c50da201540ed81330b2d0c661bf879b130e3a848d6897084af155c2c5893282cb018c08b816514960dfc12b8303145e1c4439d88df1f6a0c621a3c71f19510c661a384470f36103c2068a4d13ae27fc1e4827b13790c0e525837f08fa11ec3558725149a3eb438689ff0e763efc750425794960dfc0318a4109021c3c51786ab1e561cec1a78411081e234c4bd89d71146155c12c8a371f46290a0b2c79b02ca0dec1bf83751356299c4f98257140e0ecc1a38847111a086c11089c7299e295212bc73308fa11ec3ac8fad0ea21ca448441658f3605941a38f53088e0eac207840d04ae277c4b689cf07961d64981894c84af0594223840d1ea608248d689710aae34fc2cb4165822e212445388d7101e1cf40b2811714aa11f423c825714b618fc7a889ab0db2277212bc303096a50e412b430398b2095e4d5820906321b1436880550606277411f943704e22e8a0b2c84911ae1cf44258897101e18dc52d8645135608e412b84b90bd1045e5108165141614442178a2906fe045c487879b14561cb43a58013002e006475083471ea627ec1d583cb12ea1d6498189568e5b28ac5058a2906fe08242808013002e00640ef81ef03d6255c4ba843302661cf446f8fb51d4227ec3ac871382ea4c0c0e983e701720a0a08bca0b144228a41bf8013002e00643d3871303de07ac0f8895712ea24fc982811713ce24ac4fd8fbf109d1c4e5168413144228a41bf806308fa11ec223884911ae4edc50e8713122a1cdc3b886d301011c4e3968712885f0594288842f14162884514837f0f3628ac487891d0e7a234c46f88391f6a269c494897526120eac1e294d913cd24a60b28a0b0a2210bc514879b1456243c1bf873d11a620e40998209040224a24d3c20903be07ac4ba81331253498c4cd82ed05ce26e44e9827b072e27ea48ec47b08f24f9a487c59914161e6c515847d08f6243c1e283b313ce27ec3948fac921f28845148a0b0f3628ac386893f1ef2237c7da88db102207c41bf820908fa11ec9808ba70886) (q (ReplayFast.packedGroup 6 0x3ea119c11b08fa11e41358653071a08dc1cb83890e4e0b842e7847d08f601d413592670e121cfc32981170412004c00b801908f20c1431a836b0466060c04283af1a0e29a44ee89450d4a230403384b31bed0ebe1c190952c110e5e03a823704d60b842e7811b022e11f423d951f135e1c9c93386530e121cfc4d282e104120e5c182899f131a14ec460439788fa11e41c6cf4f063d0e2608d8013049608a2179c2e905e6274208dc23702361c7c10f926708f235f423e847b06c252020b2c16514cd0bc61638275804e482211bc2370da213e411b84f30a9908de48e8075022e11f423d8479046e1c8413a82f10f56018c1bed59f29010bc611b87a103e109d6178827504110bc6178891d046e0dee390834f88fa11eca4042f18412018c32a807906c611ec23c8ab884eb1cd455285ac846f08dc03a891d041211f423c87a30f4e0c6c3628055069e09d402f82f10b1601e432886db0c6a0dac119818306f60e241be8a390bb625f21c4c9eb0ba625ba1bec37d133e174c4b5437d86ee20aa1bdca6903b227da1bac33b149e28fc4c4433b867625ec2e589788677174c2ed8a3685e301d43d387a3069e0bc403a87a704121e8c18d86c500aa0d3c2808f5b19560cea1a7c20909fe13cc10a433b80ea1e9c10487a306361b141c684ff206211ac0d791c886070f7405342f18026005c042911704e90bb610483fb0aea337211bc075046e1e8c10487a7063609d41d5850105da109465583fa85db1e8c10487a70636004c23d801708f202141c6846b06ce2ae213ac20901fa03ec3628e3c846f01d4110c20909fe13cc3d38215841616fa0f8c2150ca9046e3d1807580ea046c0f882158486192a0f8c075023619520f6c1ed096a12cc6fc41ed9bea12e479e41d388fa11ec1be4075823601d40f681d30f3a285a0e9c075068e0cd408d81ed140a1ccc3a7875113e208dc0e941ed8236074c03a83470b9e1ccc3a7875109e613e40f682f305e2153462781f11366087c4c741f1822e11e419a8d6b096a30840ec83ad04e226420f6c1ed022e046c03a8347066a1ccc3a7875109e611ec27c847913ca27e42a68a0f0a764f9c2da878312aa0edc01d41ed8f3a01d20e9c075068e173c08d8a610f3a286417982f11356087c4e3416594c219ec4e3407582ca046c08b84ff09e613e42a687ad00ea298c526853b03a608843d6846108be13e4279854d0412140400986952062029c1ee81ec83a7109c104850108fa11ec01d81d3076a3eb43928283146a109408c894683a70c64095c209061e0fec009801705d901d608d87ad084e13e4279854d02ca045c1048013002e01d45258a490256074c18783fb128207c41e8895d19ca09d20f8c28b0bf6082423c803b023212cc18c8fe1013a38e20e9ca490a0213cc34a89bd0cf60f3c2a2412b87560c641f983dd137a27fc33d85f880eb059408d87ad09f213cc2a6807514c20de439e88d5111a04ac22f8461042a082428084f300261a5481880a707ba2afc502412b823601d4530816506f21cf446e87b90f5a0ce40e9812b199e0762095c1170972046c2138209061e0fec4a18f7f1306081423589310b2d01d608d87ad084e13e4279854d02ca045c1048013002e14ec09581f100760f441dc83cf12ce281c4e3820b013a1d6413d830f193203f49818075010907c63d684ff09e6117c23081f104430fcc2df41f18412140427980130d2a4ed4818412b822e14ec08d87ad09f213cc2a682090a02004c0e9845f08c207c41ed83dd025507c60b2811b022e433446a853b03a622343d681f1042b0fcc18c41f18756112455f867b136907b63d6850106320fcc14341d382361eb421384f909e615340b282090026005c01d83d107720f3c0e9830f07f607b4176895283db11f423d8fad0e4a16620e9c2090a0211f423d83b51f5a1c9414189bb084a046449a41658236045c279847d08f613e40b281f1084e153410a89f10e3227ac4f9853b0e72235446e888d112e088401d81ed13660ef40e989e283db08240098017061e0fec49b81ed12a20bb61058275813a326404280fc83db07b42f4422184420fcc1ed89511ee2278a110c46108be0eac4f882090a0213cc0098695136640c433d80a70eca0f743a289e2842b046c0f887330ea211e411082151afa1dac1b581830b2d09661ac83891af907c608d87ac82cb046c23e847914c6299c4fa816514360dfc0f883ab042a3d4412189df135a0bac6418fbf299907c60f882158442194a0f8c7330ea2286c3ac8a0914c611f423c8f510486277c1758225063e0ebc04041658e661d443ac8a090236298c533847d08f205941128221139226b432983bb05de3d444b489df27f239cc51a41658236298c08b82090a0213cc00984f9149a153429d803b08be11841f683ef02571a54444411b8f3e045c0b2812b03e20f141d983cb042a0f2408d83ab04b246b4751425988f611e413a82590e520c0a13ac7330ea21d6411289b484b3045c23d847919b20d3c3ac930312ee096424085cd119628e212cc9bb04f62754173821b13390856399847d08f625444a987591f5a1d4439482ec83e30dec0b281f10e3204ac23e847b04ea0e5c52589f306ea0f9c50387591f5a10b4392821507860cec424421582560824208840f130a277412c82150ca10f0e104850108860f0c0ef81eb128a) (ReplayFast.packedGroup 6 0x1bb211ac1e700c60824279847d06ea1ccc3cd8597040e4dfa101c2090402095a0bdc1e700ea11dc36286d1013e05ec23b807508f23bac7768ef10a4e19642ab8235096e372c67081e700c6082428085970b1e34fc1bd82032b7a1e9a11ac1e70d7211b447c8541143e21ec41985c5144105ee23b807509f2005c0f386b90da63b5c77886d11dda1b1404f865905e608d406482bd08f23bac293846d02f623ec9fa897b10f6220441988bd0bb243e20bdc47700ea13e400b81e70d721b4c76b8ef10da23bb4362809f0cb20bcc11a80c9057a3384031850109fe11f423d8479060605ec1ba88cb0b0e29cc3b7875d074208843d3417b88ee01d423c8eeb1de2149c27f846d00321e348d686b3030e22e40bd80e8860713fc00c85c70b4217244c480e9235a061a179c47700ea11e4775852708da023402282c71efa518c3ec8f63106621e45f442ed80ea11dc23c8dd71e1612dc784418585e6061450b424380ea11dc23c831b1aa1084612089db04823a944f041e783ce24720f8c6a11e75079e03a81e7144e07c438587210e4a1ca45158a291446279c1bc873b0cee236c44e860683e3079c513824304220c0c0f89056848713cc27c854c83e31dbc0f38a2b09fe472423e847b14521eb43d182551f5a279c58689fa83cf15d423c807508ee07c427984f91f963cc46a6830320ae0e24121859708ee01d423c8eeb041213fc23d801709f200642ab858706b60d9c2f3894112f6079c0de81b71d123b04064818707460c14235424388ee07c403a847907123bac6a684f309f23f2c798820905da090c79a85e71492290c35f86a31e120c044eb438980ea11e423b81f11a9a0c0c1bd83b683e313cc27c83bb0a9a01d423b81f105da4ccc65a83c485db19543928479060613fc23e801308f635f41b5835906ca43840c1838906f647243d18fad04060bb41f9822885db0824106801905da03842f242038412083427982030db641cc06a82ec87134a8410441f189e613e41dd854d06060824280847b00f20f140f894090eda0c343d6868f196e08341fd877501f907c627984f90776153410480790b160f0c0f8807508ee18ec1358c6b07110f0e03a847707850eee2ba83ba878737bc25b8f36877713cc27c854d07760f142cb830306f60c0c27984f90a9a0f1482b847908fa11ec3d18fad03e21dac1e18652878b01d423b84790e9a35521e1c50126c10eee00b90f6822b27c408a8964876f082485f83188713126c51e431b982a12dc6ac4303860611dc23c80751aa21ccc39a8737041249f43d185ad0b6a1e0c106895b1a6206646704303944e01d423b87350e66289451682378d42359a108c07508ee35549998c4f114101d603a83b6830b0b9c4ed41178796213203ac0750605037e01192b880eb037c18d86d3041201d42a586c500aa16341c484e30f4e08dc104850109fe00648d682870512027421882df0422061408b43b781be0c6c3d643af934a379452c43978052432218dc303072e01d4104879f06361b142c48389040a0dd21cbc30301be082428084f300ea1e8c213839704164fe41d7868f071a4f641c443af860601d4104839727f2082c1d7830f013a0ed610484f309f23f2c5e943af8026191c114439789fe037c8e4438d8412082c00983f3193208ba1c4c20909e613e47e5839686fb082428084f306360c3c34a430381be13fc27985b884430d6c84840df81be137403a411b94260ec450140df84420c0c3d580df0a020ffc06f82090a021b1408d823706fa02740cf96028607037c1fb820904160e34170890b075e0e24181876c875f082406f820b071a0b841cb8074871b037c1fb8209041601d42e7891712161db41cb40df84420824280838d0f5624643bf80df00ea08241cbc4e319f90e363bf80df02360df610486d319f90c0e1aa85cf05c211aa06fc2090606037c07280cd1dfe088403a84790b12159c258876f0efe0df40148397090a0e34689936319090e5e23c8d6f192e121494f8374871b11e42428f9110fa0e345c28c8f25f6326a1c6c479183a4d8c5f9437d88fa29cc562836306be07741ba430382360824181877f08d25412181c2210f561dfc11bc2090da65412110c2210e661d3c0e98075002608dc3238230846f0884399874f03a6547a110c2210e661d3c1048237013a046ca8282e10b9e1dec82b42378ef608da119c209046603ea11bc79d044201d410484ff09e611f423d80191f5a32a40c2836306be173c2dd82e10b1a01542718cfd03ba0842119c29901e90886399807504121404279822100fa191c32486930eda0a2c125866d08f210046b58c2105720bd463042218e661d3c0e98cb28237138c03a411786d6077203ac20909e6004c00b823702361b4c03a868d0c8a1b441108225022e021411993051111088611081170467046c11b86451969045e08d82370da601d423e871f0da2018c08b847b08f20df2110c11b046e1b4c03a868d0c8a1b441049041206101d627984f91f96046c3628075044208cc10484f30026005c8188cfd010a0e341cb842107f60f6c181439780ea1e9a1c6c20900ea08848188501050e082404e83188467046c3228236823701d43d1811b0a0208cc93382370e3e11f423d801308ae317a1c4c36906be1db2119c233023608dc03a861704e21eac10484f309f2153402a95050692))) (q (q (ReplayFast.packedGroup 6 0x11dc040803b1e4637841219619110221e471b88bd019a1d0473f4389802e08242a5830106561924176837b01f9088603a8a6714ae08844d6437b82ae01d410484ff09e616fc04e89c7137e08844c5430189c6005a176c30105da0cae0ab862704121b4c19589c485db08dc03a847706f60bb479143758ef632a2176cc9d06f60c043af8157002e12c423c838906ea19243cd87a104ae0bb484792b10a8210ec21b887b11020e6441086830d0e0bdc32e886f114622a446988f529221e5453441f194c2294c2f5870f03e21ce21c4c07508ee3ce21bdc3010ebe055c1bd837f00ea11dc00b82090a963564324806317b20d3a1bfc017096212321bdc30106eb055c3138a6114a627142f5864d0e1e01d410d89f103e243321a4cfcb18d50cae186864c8603189c35c815700ea082423b864d193a31ac1868301138e26fc4d88699107e535a11bc783046d0c0e03a84771acd0bb6176837513550bb61768a11125e265a176c23f05ce0dfc4d09491107e3f3a15ac07508ee11e429085271e61090e00b84b100ea11dc23c94ed0a82147479a4237846e33141d586270c9a086c4f6832b14cd08de00b86490026406a0f3c0170412152c03a847708da390c0608ec282af189c00b80130516055c0c181e7014e08dc65f40a780ea11dc04f864d08ee01d46b0809f05161404279801304d609bc7868283050e10a412187a30d3e3d5c053819f08d61eb2121cb791f51079e0ab86270486079c32641d3846244140e941e78516004c118826f0e46079c1a1424382ae0a2c00b8013046f192411642218e1e53542f581f1ac02236a0c1c50109e6468a0abc61702ad0596321869482af055c125828b00f2547c0b2818303ce0c0c1458501197a24820f3c28b0a0256720b2c1e70516055c125817b00f201d423e847708f629841778165068e29a43508d670ee23c8a0b2c07508ee05942a28f0d08be1eb20f3c28b02ae01e403a820908ee0eac0c18a6105de079c65381651e1a0c1479d86a313b9079e14580790756060c53081570496547c0bd80750a0211dc1a38a690d42359c882875083070a2c0ab824b2a3e08e41c19095051601e400b84b100ea11dc1288baf05c22f2c177869f13b6285c1a4842320d505ee009845682af01e400b864702ae26940bd89ad0cf6060c2a2807508ee358414583032a3d060e03a8477134a05ec4d6867b08fa11ec1e783bd131e26443938fad03e226ba0bdc28b002e01d428084770026190c38f864708ae26941a389af0d42359c4554157802e01e4323850109e60a2c34a912d134a01d423b83470eda08dc4d7412b80ea1e0423b8d2d1a621db203cc643002f079c369812b00f2005c0bd81e700ea140427984770d8a1b4404f8f0b02ae092c0c182b527aa547c1f1909a8307079c03a86d100f211dc785801702f604ac362809f02ae092c0ef84f3002600ec21e828f053e029c4db951f27f208840c1859882af1ae40ab94050075055e03a84771bda10f414782fd103e1f0c0a5847900ea11dc7988ded007e0084034412b802e05ec0ef81e70da204ac1044079802e05ec0ef81e7041214e403c812b8da603f203cc539002e05ec0f3807508fa11dc236851f0bce01e4121812b0da61b14176809f26a6196443c9079158a01d423b84791d8212dc6de407980f205ea095c07508ee11e479a84b71be1005e0f3817b0da211e403a904b08ee1b1404f86d30412140423680171e623c2479a85e726a6196443d887920f242ec7b18ec12c9e3a240658e4103d24ca478e401783ce05ec3688075002e11dc362809f0da61ae4104801302563c2c79c815701963a2cb2782c70fbe208485094930075055e03a847703ce05ec00b86c5013e1b440958f390da63c2c23c904b0d72390c148808b0cb201d423b8d531aae017c23684bd10ce21a446e90050fa61f2c7ff88bd0cc2403c9a78f6f0b3a1c5434c88910bd61ab42e38a4a8257079c35c943f10f23d8c91a812b06f6079c35c807508ee1b1404f943f10f642ec43c8063200a01d4279847d08ee11b423d815718aa391c3b890730cb241e4709437b89fe13cc048815706f306bca58412b83ce1ae4104807508ee1b1404f943f1106200c440882110f642ec2f386d308fa07a409580cb1cea322cae08ac51cb504ae0f386c50da604aa0f4c19b0526025a095c3ab00ea11dc0f3809f00c61ae462a8e2d046a1a7c21e90a1137a283c15e8f830255055e03a820908ee38dc0658768802f079c368817b002e01e62f38a20802f079c03a84771ab21b4c785817b03ce018c1048a21046a005c03c9373127e155c0f48974802f28a4510817b03ce004c23d801708f202144cd81570706161c39e858f143e234c2da85cb107228ac516879f134e282a1bac2e714310c0e5bc875085e719640028680840712dc7d2417b82f6080c0f3806300ea082423b86d10da61b14785809f1e720dd4721830301a632d41798e8a86eb01d423b8d59063706ac11a430380ea11dc6f686591e16082423680191c8603dc89f87cb02e22f9476142f3849602fa101c20302f5095e03a84771e1d08d627f84f30b7e0dec77f42038a72080c0f3806308f611e411a87370b0e055412b837b0b31095e23d84790b0e05541ad873709fe13cc74e81e700c6082423e85b926fe15d410583430f4e46b4487892300ea11dc00b847921ee) (ReplayFast.packedGroup 6 0x515c291824b0423387c86442098a723c945748539009208248ca8ef48413351c9788eea83e303547158dd283df06841cf955083cf44a4ab182f683c70cbc19887ae83a700045c9418585ae0a2c43691630a062ee20c0c035274905ee3929098824b2e8c78884b91bb1048632c86bd1531000e09280030241055e95f964e826b065c2f39520825716aca7f411b826a0b3a08ac001048e006a053c02501b6026203ec4b1164501e6027824880eb015c9868535057a15442574019806e48fa00bc0f32a19004e1f094d88003005c0098bc10001005e0098001003204ac00b8a1300ea0ccc19a89ef075a280a03ac019002e290c00087790eda32a439b8a5f0b9628ea00bc0010cda01d2009c0010cda004c00b80758e6a01d200bc0130f3a00043d0866d0412005c182821103020c0c3b6401780261e7400c8a5f00021e04336801700eb06043b6401784121cdc48582050675004e000850109e6004c3cf868f0c0600043368019002e11f423d86130c723eb452d8a5d13de280c3a283b92509004e00086c50f45000600b807d0c7a01d423b807d002e08242a586b9003212c423c807913820c4c0098f091e16147495985411bae21e442e9347094239d400080cb15b238b2009c019014e01f427f84f3022a16fc3cf8a5f1486082403c89c10626005c00985d312fe3af43218790822b006452d80a714ba1c3403e80791382005c32489a314260b9c4ec827b14060ecc20681e329a5029e03e801900f2270452d80170c92268c1c180750c861e6c3d08a5114be290c38794d511be3ed405389610b6a15b451840a79426104c0f7930b088e046c173827b13b101e600b864900260a2c03c822c80fb006400b80750a0211dc009807d022a191c3208a591382294433c8d6103a6029a08ac07d0032005c03a820909e611dc27c81150c7229644d18157198605ec182834882f701f408a8019002e18e44e08a591346055c33d817b14b9055e00b863914b2270417784b100ea0824280847708f23ccc7868f3b0a4e0cb47468045268e218c3f09164822b01f4009822c81cb0fd4235407d993a0a2c00c8017096201d4104847708f201f40ab8301030a3ccc6f79515007e217c43190bb0f921f848178e45013a008496a806d00d63bbc07280cd022a3c3474682e91ed10616180815700fa0a2c00c81850436079c36081f083cf11dc65181e68437005c25886bb056a0dfc53089f1188630620f3c28b003201d423b81e70436375c104830f0f560dd43d6421baa2a225481741e780ea11dc23c8f34830b11dc23c830102ae01f400c80750412061472081f10d82079c78441f1802e004c0f8418588ee005c180815700fa006425880750412004c0c2887910ba54549a38d9b1b5a033c6eb86c103e329643208639045d06160ab851d08ee005c18084b100ea53b42a086c1030a3c3c10481e781ca033c119418580ea11dc723418381aa3c220abc07508ee0a2c00c83011bda055c14f8e4282af11e403a84771e62005c258902f0f962174292941280fb08240ab801709c60a7c112820908fa11e407b80fd00fa32bc16d821b2495059601c927082af0c3c03ec33313d21eb200cc07508ee189c00c807d02ca027c64e81f102ae060c4e489c70e1a059403a847700323cdc0c289bf0bd60884300418580ea11dc04f89c5002e191c4c58f3b0472534c35f8d3682cb060c00b850109e60594362807d09e614040c182250d1d060e03e8627030a1b1430b81e70305061603e83330e4632a400c81570c4e01d423b809f1e7606140f8c22503cf086c3264185938a1a844e5418180ea13cc23b84f91f9632c20b2c165030501f603e86c500fa060400b82090a0213cc0c28695013a1eb41be81e6830b1dfc03ec1810032189c03a8477013e35746b0807d0c9a06140f8871f069d07c6104809d002e1eb418781e784160ed20c2d51f00fb006423b807508f23ccc0c0818902ae005c25882090496191c03e8def004200fc03687c121764f2c722809d138e26fc4d985eb0e1e484c5554181803201d423b81811aba358411a41818efe0c6200cc0170032190c3138019030229840ab89c5044a079c4d2823913e2433446d881111a623bc45185fb0c3607641d781f10ebe1a1c45a8823046e285c0c283ad125908de31384350f3a0be453282411eca1b7c31641f193e211f423d8a63077228147d687a283cf191c00b41818032005c323807509e611dc27c83490032060410481e7060a0bfc0bdc17b068e1eaa0f3c5011fc506060c082090a0224643d6418180ea11dc64e8c6a8033189c11b82ed03ce1ae432686b9198a0824186807508ee086c6358cc5041201d427f847700321e8c3d68427071a326407382050302335c3d241e780ea079c0f8422190ea338a0f3c07508ee005c104854b08f20c041c4832b0c920bb411b815704420e8c3b1876103ce090c1bd887b10f23c2412b885d0a3a0eda0f3c075002e08242a5806309e611f423b8d591e724dfc32c831b0346079a1bdc479046e005c104854b211e0bb4324822102ae0cac03a830107120e8c3b0876308ee090c43d8879217621741bd83b71be244fc72343b78732055c3978017096201d423b846d0cb246c42f58605113621d445188d50e7223f44d58a4b106650e42ce85c50f7a5504607437b802e1924176837a8747005c25880750412)) (q (ReplayFast.packedGroup 6 0x3e121a3c0010a0908de0008f448037000400d41f19166032c00681f1068e08dc1ba96111b960004b0880d51cd201146708109005a563c5bc83872a1e186c306870921fa006c08780e917ea0cca1bac00d019607c41a3823706ea372c0128271005a3bc476b803528221f4c7ff932523610dd61be829106ea371a1bec66d0a720154262877d0d8239921bac02d05223b7c13886bb106108de1ba823709663b841388ef10526147423883c728ce00942fd95c70c4e35ca11bc2372c223b841498ef12c22035473494e1073213a4ac742378a3a08dc7708ed705261b041e38c18846f19b429c8055046e1b040408e6505261df211bc027098a08dc1bdc29301010dd628e8dcb1b9212ccb0880270526371c1a7c6c12a950d1e0f880cb001a365429c8fc51c521aec1a3851d1c420d26ac785fb072d0d1e29c8e210cda1fc47008e1d046a38a21a0c78b05af0b5c14584c526de458c35c85672c550b5e344887b2a5e1ae416b433b857a512219ac5fb065f0a9447b41f1801a07c46e591891ddd07c6006832f066a12cc006853903e2053a19ac539066a015476e8e6f07fa1df219ad189004e12cc28e8dc7006a327c6e9432f8196389c00680cb23123652156c4b32739032e1568b3d065e3f6c156832f00664a440748f990312032c00685391b4e371ca38852321d63744360939486071afc181432f8a2e0ab4197802b27790cce0818331a33644da197c0cb001a369c6e68dc71b96374c11ac52304690c662fd95be855b0ab497882ad01c200346e985171b9a032c6d385231b9612cc14c80291ac6374435d881921910ab6065853901f600aca4982ad019614e407d83191fb63b5a18cc2ad0196399476c853901f600ac18c8edd1dbe12cc022802b0d764be4138829f057a313482082812aca566c30d88bb06850cae9bf93830ede29cc2dd43198a2e0a9c333959b00520c6435c8b828633199c259851d219217ecb018696855b032c29c80fb0056524c1564303858e4be2156c0cb0a7203ec7ed82ad1dc6032c29c80fb00563bdc18c82a72b360c0a18cc6bf019639ac77a891306320bca181c0e9019614e407d82ad1cd63bdc163802b0f9a06249af42ad819614e407d802b055a4624181829f2b361684074431b8c4e571a189c2c726bd0ab6065851d055a39c47348bc510f60e6418989131cde3dbc18cc5fb04e23132189ce710a3a39a425986bf054e00a486485fb2a490c3e35c90c88607023412083030fb23d8c43c952f1dde342c7784303811a5524065901f06050c3637a917c860711c41208e711de20114259952f25f221ec15e8c4910650c069f68286855b399c7748ee1046b407c95f8bc481973c94065421b8066524a065d26d0a72032c3368055001a51b46e540cb8196086c14f8f8c843714e410d966f0fe23bba10dc0cb001a3e4c6e840cb801a032c6e38dd30436374471e8dcb28e2003406580332926372414793c910f60e6490891b084431b148de421b801a032c5ff8109016f00040189125278e2dd405e80b71702006c3ad85631f9908463338b8284133d8c2a3400d801a4bc41104113a56608fc25b945520020e045de400d801a0ab47778303001a08447108cdb19be08d4110821b0a3a12dc9b68ad910f221f47b187c3265e39a41048ef0801b084411a822105c2086c28e84b70a720ab41808049029e3804713808d0d7645a495c811300190c0610882ad0442086c77e96111c510ab6000861704420ab436492e5219e3e12108c51706020884170821b055600c47c5959b019e03a404782111dde39a401081030606003601f84b708e222dc9599455200221ec11c8381001a09442f887b11019084611082ab0062566c074851724ea06247c580cf04d60c0410d8211061a1aeca468e70861b523473743038d763bc2108c4b70a3a008c108430184420ad601882b304d6461a121c51d096e43248b4952f256651542f5871b10fa08e43e192db07023a7a110c243056a3874110821b060222cc76b4301803e3b746688ccd096e14e402a8b6b1cca02bc6528fdd25ad0ad61218221056a49b476b42b58062145c02f853900aa33f41808e648487088410d803f096e14e415a86c107fa0c0c71391d9205e0ba43e58f63274622cc12143038a2e0ad4360822100be14e4018926d1dde015467e8e6f06034a4405082ff81d20624a4642b58436088445982b485db18741a042b5856a12dc29c8235046e389c71092fb00aa515443c8e011ec6407c0e142b58a3a12dc15a82cf1dde337c66d92fb0cb25014959887b10f23b84314839910ba0a3c34093272c6a1c543b08605113615ec3de42cf8a3a12dcacb42b5896e14e47788efd00460154a2a81c31ce1088610d8221056a443c76b42b5902e38745b586b9209d095e30b95248443086c40b910f046a147425b82570d7e1ae41108b8f1c51095e11a803f0a3a12dc45b887910fa21743e1932700d615e40a182371c4259ec8b44247a19245a438d8166848739bc02a8eee84831b045bf4237806a2b6211ac01f00463882119c24d16e108867788e21006a327a10dc22111663bac25c821b1c46053c1048ef684433b644598eeb0972086c7118181217621ec673417b8b3205ec2cb421b91663bac01184b9102e086c1358ef50062552477b86bb255a432210dcef511663bac25c80230a723b6402a86c11cd6) (ReplayFast.packedGroup 6 0xd06259834085af12cc16b456d8bf61b148404233a74a42ec43d87cf0f861f2c42e84b326de1ed438d851d004e02dc11991cc85af1dfc16b424789661474a9788791ec621747b49347057e091a2b1c1970019098613091d88abf5114040415d82ba055486141178cb20a4435f808b0a3a011480f82c72cb61f643ef9463243a42ec1cc8d0b10424d4c04b91e10e920be4a3c8715022d155e32c86bf00ba1474702901f05e60b1c37287df0bf6092c45e831b0d6115462d385b88a97009426d4547ac360032293c5e70019144e0068511804a179c26d4505a87e0032280c51d096e007c05b44ff803e12dc28e9453116e552c43c82e326b510c6841800c869f54040064111804a02de148834e80bb126428b80b7086200c47c590fb01c2017205bc0b70862044425884b70966375c1389077097b501425e81be82230444a0285172b46125424e44bd834e127614f802b04e208b4820861b06862b3c1ab82df2aca429c1404111886202dc25984b7093237c40188111097a06ac90c87eb1bde0a2c28b808d000a407c8f087d90ebe49346854431a8e202da1ffd4f91d890f460cc8544816f145cad080b6856b54ac16f9041189a0d648b0425582b6144a05bc4990a2e02dc1ff82b5006210c400682551f162b2c07083d11b49095605b83ff056a00c42188499001a095428b8e571d6a1aec37c84951b7110c687d90331cad0ad624c8031056a43ec24e805f02210ad605b83ff093a12648ae800d08620ad224ec0310a2e126427f8f8b21f6127227fc3ff016e36e4022849921de49c400642b5a4da3ab212ac3ff0a2e13fc12a8acb056a398212ac4990a02003412a802122f1140687f84fe89f31004633425589fe02dc1ff84f90a2e3e2c070825489ff02dc1ff8b731d6513e687781ab1b7247fc6e143ffa7220ffa24ec0e102210ffe24c915d00190c667dd8e7a816f49b4a02851d016e1b042a0887b1fba457412a849d06320ffc75b43198a2e125418c8e5b008a0c0c7634319816e1b0428e85411102208424c915d001a509c1258318893b457405b851d0d82150443d87f5093253e400643ff805209c4ac4430d99fa4ef205bd26d016e457428b83ff016e0c3402f915d09320034170853900aa12721ffc03100be0b8429c83fe861b501402f915d02120b8418640b7a4da02dc24c915d001a2dcc6e18ec516da4c7473042558932044205bd26d22ba13e4a0281090932003417085170a3a14e414f8255016e597402a8dee84ab00c414f80a320b20b8429c80fb16e63a342a28271005210f462690410bf6186c12a84e321922df41778b9a89f3457424c800d275a55f43ec44f39e4a36aa274c2e926d5131633396028663011419844bda1de40cc6d644af8efe3754633430d9f2614e407d80b785723e4c05b86670619126e6d480551bad044e011803f096e14742a092f9022621e4a8e9364879f577482c42ed8a72115c7298e451c6608d470541118062501402e862505d901761e78517159600c4155959b04d6501442a90410c3654b41a1835b06b2017400d813b0222157c2c943cf8062145c0068539102e0f3c1ffc0fb27790f3e29c8055079e3e5c24d43cf80620a7cacd853900aa501428e849d079e0ffa24ecdef20f63b120e1c1c30046515a24dc6f91bad0c6643d8fdd06323132246d1891b21120e01683872ad20004856445788ae39121f0c3e11b79054629c815100a911f602a8f3a82a30b840a8447b874e06c223cd38d06e911de362844288db16ac1ba446b8bf6117e362842488af104c72943f387e637ba224c0e121d90ffe6f08dbd08920ffa229d07b1d5911262f39353088f41c4ae04443aa864e349fe4441a0f6396a1ddc2350cb2147435d84b329da220445e882500461ecc1dd44378ade10da21dd2c923c110de2ba9084886300a402284b325aa052c3df951d27d110be15183f086f3145c1bc442d8efe1b146ea85370f5a10943d184270f8a0e22212c77f1baa550a209c04900a9103e3bf851705661b34aaa86951baa4b4c2dc440d8966147484f924510f621e40a1937887ff49b46eb43f9887a2b221fbc78b0576539c0d7801d219507c601181f087eb1b04ae443f39d1a035478643ef9d361fc479d43ed896649c21f3c72f0e6212721f0c1a51bc10f6e35d908287a312dc61e43cf8d821be21e2c43d18890f0e6d980491bf90546259803f00464914a8a806d02a2121a1ddc04529da1aec43c92f91ec6044c75d43b980224a6a1d7c0231b1507c60a59244819717ec5ba400d83e200346e683bb03e23bdc0658e23001a37341dc80d519d204240a784b107863bd4ac785fb00f23b8c14985a480f309dc14a802d0452563c1c3950f26ae020c1d19265075e579431b8078878707c41dc800d1a8a37321dcc1f11dee032c0f88e231db200346e68fdb1dd606043e58f63077239ac29c80f91efa0ef601b8806877300340f88dcd0a720ee43f883bb9fb63baa1dcc0cb03e2388c76c800d1b9a0564775803519d2042436295430bf64e34a938fe0876f0aa4aeb43b5832603a21d0c3a1050d082610487ca875f09dc18482d121810d4613b855a800300041a843ad8002114a09ec00102790e8e0008ad0828300040a0439780022e02098c00102610e36000920c87130004a5242278002089a1c1c0012ab90dfe00091b486fb000480a43758002)))) (q (q (ReplayFast.packedGroup 6 0x32176c2d70106044c1f682ed09621e4c6458c8901b606741928e7e87db020c08984990ac50bb603c81130a3a044216bc08300f219b4089851d0a721264259802700aa02dc04d8c85048f036c0ce819707da0202041c02d0226017428e849904e2091c054804511160b5c2588413004a024c91887cb03663d8c041815b07724394b2040838366343c04d80a90a72003407c92bb28b6020c1768eac889b232476344138932091c03c81130522025c28e90bb10f64d4c2f3800d292a0b5e08980252a72024a123c079022614e424c8247096212cc16b8f270f2600940068093081b42ec43d8c6b287d0b5e24c804d00f214740898291012e42ec43d93530932149a123c079022614e41238c6b27ed091e08982711ae23ecc90f42358d820a4460c40eba20e003203cc07925e2091a03cc1132312091c06a85e104d20b8411a840100be017424c860301d6358404f802501261f2c85d8f6329c23da425882bd052a01e468b831e848f4624200811309320b5c1238d2301b606740cb854507db0c94006424784e23f6c16b91890802044c02e82471ac24a2406d819d064a151216bd189046a044c24c8fdb05ae3c3435f802527ee024c25887cb21763d8c43d901f1d1a1e4c2824247846a1afc12342d7822614e46b8888b0d7e0c62156c2d7022503ae134809f2512067407591430a8908d611a918902260b8402f8fdb055908d67ed8234867b036c826800c846b08d48c48f3a85db16ac91c423582264624176888b046a0cf41a4c19d0a890cf669181131116100424c8197001a036c192cba504e200b4271815b21ee4d5c0278459067a2ed211ac1130efa009c2598271005a08d2176c53923120fba123c02d040508d6123828d05ca15147b487d91fba4e12101c831022722cc08941519a2e40ea089c05d046a080c0a8804524e2044a11ac23502a2011408983db02a20114089805d05da35141f68e4485db044c0ef805d23120bb211ac05d046a391a18dc2bd2a0d08d6089926902a107c63b785b882a322cc02e815103e208d46c841f182a201740898e0d2c2e07c211ac15100ba38340f882351c0a12cc35d851d069108d60a8805d1c0a0c6c0f8c05d02a2381470581130bce07c424641518226077c02e8539081a19b40a88e47009208d402e84711c8e196408986bb287e21e40b88e13064a1be46cd43259c8e1aeca1f88831006179c02590f702860c94abf8e36864b1e0c037907282a319b408981df00ba14e4259841300aa0c942f3815129c5103629c805d0226077c22b81090c810eee28a8b608637044c0ef853900ba03e470684b329da21e442e86bb0a3a00a437c90c91b2217ec1388807006e0c6c250415190f621e443e8fdd10ba1f0c0a842b7856e4fc2192c0490c51095612a844d278509562e485c50c4908d65e48e028443185c110404d805a09c40ad84e3010a01340e1c4e304a9044e0e1826b05c2017411a8c7318de126400688b3220e391c6d183251c1a044c35c9028864b01748838da304d603641dd8879116e1ae423487ab0b863db419241c38c7608d424c800d00ba394c1fa8e350a3a14e44598e4709660154a978e0d10f2011442e849f0af210342c881c31b4510362b39376877731d42288e1b2bd63a0a11ac63b0932003402e8539046a09b41dd84b1096e43748838fa487770eec35d94ed10fa1f0c43c887b1fba22cc883840d0bd2217428e93270af2017488a8e04881b53b443c885d1ec6017428e84710c86364424f808d1d76175ca9443bb80ba382c9788e45096601749788e45008a02341708471220e368401185f904864dac9108c6907022144206933f090e1bac38d85ef28dd09b613595e8846b18ec24c800d00ba11c4323823507ea22cc1dd826d1c0638b404684b32a5e54a4226c8791ec6217475d85d7278909b613888b3046a196402e8649096638146298c55203e056c2ab87d921ee0a2c34f8399009e0134a32826d06e217ec226839d0cfe1d7c9d8464980ba14742a088791ec6217480f8e050a3a056c87b8037093e15e49bb85670b210eee02e82030c9219f470183bb1c59080e29c8499040519f602e851d0a82192443d887910fa00fc7ee885d0f860c0c24f8e050af24452326c1a3151108d602e8e331c1608d44598e448c9301746c88adb1b2d191e02e853900aa191c25884b721ba1e4c6cd46478a72015402e88b30c8e04bc6cd46478a72015402e88b31c8a53b443c885d0cb238b462a8c531202147423892b3264e189c2bc81711c2641340e392a917ca1a7c8d683a50022005408594f1168658d486985fb045e09ec3af82490d6e1e9a321c037008a238c6c846418c2e117a31ec011045d18ee30b866d0802117a31cc667054a50ca314cda301aa3832312cfd11d7518767ed8e2c855b37f478d82ad1e75181e3c18c468c0717841f9460195863aea2fcc4b70f7e1f0c634963a8be3384c66b948c8bd3023425b851d08e24acc45b88791ec621747b48ebb264e1a9c2e685d72579179696f8e0a8b6b16d4a0f45cb81b2172a2edc4b30a3a1f2c3e7885d0f863e44a0991cd2a2e508472a8239070217ac38d92da8b97062401f80270966036c0e390b10b56083c278814321b101ee25b807a8b6b182c2d2c1ad18f5164e15893388b1b11e48d54589813e55d22b8d3a50f9e3e4472a85fb0f96217417a962f2825) (q (ReplayFast.packedGroup 6 0xcf61508690865b1cdcaa24325854208c2176d07b1cb90b5e9c99138859f06748df42ad80ae4c348e980fc84cf40bc8ec954b0f960ba44a7425b9b5a36f49f58de084b353e476141d783ae030a12bc18f0bce3d1c3fe95b484ab220c4018879037a179c7a381f71d6e10f47564251832a30ba123c43d2abd090e3c58216847f0a941d042339ff643da113c5ab03a508260718ca28407188438441e585763fd20b3c1bd19e5046e0129172822f1454347843f0b71044e3af87ac81d715a42b5889080f709948454079804a47e202ec8b300b901ae14982910101017608980eb096e01e402e806b205e045c149807b29da3c8c24c80eb096e044c02e850100d640bc149811700f614742a086b9003e08ec29f81e5001a046c22e81670f7e3d8c7b482bd04d657920b3c49901d612dc089805d0a0201ac8178293022e01ec28e85410d72007c11d853f03ca003408d8671051600fc0458471204a092c18f82bd1ed21f6412a8832823755d4040406b822603ac02e8501003e00fc25b808b0a3a11c43e587cf217621743e1887b264e504c812806b29da14fc1c0823904a2202c451862d0cb6578a08bc11301d6017425b808b0a3a11c481781170f821efc3e1885d10fa4c9c2a0853f0ce2576208bc11300ba03ac8178293047601e408d811702ce443473f4167822e044c075807900ba08ec81784b7007e4094125811b05161174af48c8b0f12036a08bc113022e03aa08dc2930a0200fc25b84991cea020490d833c80bb01e408980eb003e12dc28e849900ba059c11d807b023614fc0f2800d0b120d220b3c113003e00fc25b808b0a3a11c43e587cf21763d8c42e81e30f8621ec7b483e7204a150417480ae8237017408980eb096e147411d902f03120a2c03d85410d722d7a03dc113205e007c01f84b701161474238887910fa3d8c42e81e30f860f9c997405d80f2044c075801f096e147424c805d217621ec29f811b1d1a35840b3807b001a11448eb8ec482cf3a3429c8319279211f208dc05d01d612dc28e87cb10ba044c85d887b0a821ae4a09803f0f9e1f0c812824b0c4e59a2041c66514e5017603c80eb0226126411d902f00ba020c08d8e8d02ce151208dc28b031234e202ec0eb022608ec0418a9d01d6044c817828b00f2017412b869e810703ac089823b00f201749618e8d2512413406d4079822601e4b0880eb0a02147425b8499010621ecb0a8541001a1ae4aba837b0ae1020e08984b70a3a42ec7ee93a51caa19e4a84407981d612dc08980830152053c08980831116062405480eb003e12dc03c805d0a3a14e424c80f7023658541a7411b81d6020c10181132176046c10493c10a89082608980eb096e3f74a1085670106222cac980da8407044c00f84ff0485020e07584b70226126404182e10406585400685cb029d059e0cd910d0019046e07584b702263f7472a85fb21764e9414586b90a2a4b947a64083810603ac089853902ce42ec9d2811b01d612dc08981671fba39542fd90bb274a0a2cb3582ce82cf044c0b380810bb64f020b3c51d022612dc43d85410f82473417782328237151414683188107020c07582e10406044c2f085cb022f12642a3408382260d0407584b70a720c64167823305de020c8e681890f061f042de8fdd29bd03ae03c81130116147423880eb182230540b38117023637bc1048de1052637c432c86bb052a4bbc11387d91ed20af47f1956509ee19a453992eb0b7206243af80971eba4782113c293225508260758079022e30546088b7904120af47f18bfb09ee140c3348a7318f60fac2dc420981d601e408d8def1be2059c08b82a902260824a1a86bb0cb201140458f6928c61f642e38d0a8413044c012887b10f242ec7b180931ed2036c15e90f0822f059c07580790226375c6f88117023637ba0b3c0eb00f214e46d68df102ce0124886807901d636b40b38df1065a112a0f7c45d05aa543caf4825b25ce099c27e91a082cf03ac03c811b1bde37c432c8dad182a3044089808b0a3a11c424c8dd7052244843e987cb21763ffc9aa887b1ede166ca7685fb0962059c01280c11ae636f431392a9074a068c0e290d30ca1059e35d8504823703ac03c8c110c8103ae03c81130a3a12cc01380eb0152011415685e10236059c18186bb1bb9059e6fe80b71bbd046e089877d051602a42f0888b008a12cc03c952f023621e41818f631bba3da414982bd010243c406d411b8226009c259851d2a5e45a4a5488790e363d8c42e8f691d764d1c20d823f02ce3f3c05b811a81d7044c25980790a3a14e415680eb02d2178413683c281d7009c29c81ef01d5080e08985db264507be05b849a81d701546d9408382264c8c3e787c31ae212cc01f902505de176a03cc0790106126414a84e304d200b4ac782290da6186c12c834280f3020c24c80eb00f2020c154811304d20824802407981064bc404182a905c222c408980792c220354134802d1916156cac7950f16f20e1c11482d10c1a186c87e83710e12043411340839fb6020a08ac1150c69020e08984990106080c0f7809b1a1e091a0f7c1ef010601e4089851d09320a442b18271004a036c89080b70f9612c47b18ebb0366056c1dc90e4840707bc03c802d022612cc3be8271040619e49b18e5483df020c089849905ae0bb473a80db033a065c2d5808103de) (ReplayFast.packedGroup 6 0x12c436081a3151202fc0ce8de882830af4816407782b600b4139801b00ee0502085c15b253a16b412e83b8802701540098e9702163be410f837b1d9e5014370803b031e4d7a1bdd5a3043f015474b8ef9037a14b47279031263e3b3c1bd803b051a057c6fc802d043d0dee74b8ef92b7248dc058421f804e06f4296828d087a2d3c0cd8095132a00dc3e88f3d100207cc0a188528217004c8ae80551d2e11bc727802702163b3c10f833b85160a342a281ad0f0611843d491ad080d087e0e0852d012a1f2c7b193eb2a7602c42a286570675042e72780551d2e14b46c1810b1bf2541401c821f0366057c5a7828b0a8a11843c4421f834620d41098461007606748d68a8e8217068c2d581c51c9e015474b852d1b0634f408581b30392099410f854500de3a7210fc02d169e01141d08f3c8217068c085854508c23f1a085d0e501fe00b4013828d033a4f043e7908d04e218547f090270245004e02a870d0e1e33f40098db11cda042c0a595a303aa0dec72f8a6d03161cbc0d78a7c8217015467e8e090522042c1bd8fe51cbd042e6d880231c120a4404a87d1100239b408587e9043e06a4afc814b032e29aa10fc1b31cda00ec21e819b207d042e6d88023052202543e888010faa022c736846f0296065c0ec810b14da29f40d4872e83b32a1c0fc81a92ae5042e2e485d110ee196474c40138e1a1c3c67e94830e1a1c3c02a8cfd08de004c0ea837b1542042c14886711b3e26a470b410b88de1ca43928a93263e367c011803929fa0a7494c87d90fba00ec3378fdd100210f454f84871a6a087c0338a9080271c3402a801305160a3c01d8ee5073e55a43c181a92046042c203842303b5004e386870f00aa1cac67e80130fd207640d495f90bd21af43968a6b032e39422f4c5ef0bd1076602a87e919fa1cac01d90a5087a2b3435e872d2bf229c2009c72b037a2a8454986bd0e5a29b4551872f075606a4ac981d92ae2004c54a472f807642ac21e8a968e5b052c6fd472b99d633bc6e78e2500460a4404a87d30f96208445e8f6304723bea394ce1702be3702392cdcf02be3892387c70d0e1d1c8627182710c1a195238fc27117311c3e02a870f280a138c38cc271198e499c306849d958a127238bd405093919260d3837b03aa425c324470fa06218b481884e304e2201c0278d7c8e1b1c2c386957500760a3c8ae80551b62008c0ef95051c1202543e98fff1d321af43878f6e8e1b4574386471386561c4630691e88e1b1c2ca82870d1b3e394401c86bd0cb2172c16394630b8e2b8a387cae3110a2bb2386d57500760a3c01380950fa61f2c3e78821117a3d8c9f587c30e1a057c01c91ed229e06cc38781a31da11c3e107814300d20ba40ce8a888e1b308c60f82391bf51c2e138802d0742013212ec25d034616ac0e2826508aa07247e34705a29e4afc9fa46f99ba2347c77e415782ae4fd2375c56727411b9657186bf099a2b4c25c8dfc8dc30b1c7a146df89724ffa36dcc4d20820694a9646d98046163425c8c5728ad05062cc81410b2d172e23785cb229d1ade0c59200884f1eb421387a2828315740a0468f80ba390223ec68f08f91ace01680d31e091aae6f68e8b29fa3bb2353c1890c0d180e26186028d4b4b4443d469b851a40ba34cce271b4253f4705469382ce07545504497892e43d42de468f91d21764b29467d86b20b7a33cc5e715c5180e28786028ccb0a448179287012d198e0a58d1080f701442c295ad00f517a66cf82910bd1193e5d58b470ba62eca324d59b06f607545a3464783aa2d4a321c75f176118d62cc82070655128e01f84d70b32163c0a1857900d2598c25143f185160a3c1f8803a883f107c319807a870b1cf48669113070a000a112c699219a2bac1128ac08c5b1344b3a462988aa044e08991e082ab13340aa85850b2d02fe05f824b058e0a445ce85fb0c9e189c63688b9117e42ec3f091088c4b0de427d8348889f00ac9a44349899a129c58094590b0218cc31887710f5a113c22d83488c07507c2b992790c1618640f88c7f0aca1c222fcd0852629107e2c091ef0c62554c3b895ac84730a4435e8659058e14bc5ce80bf1efa23a480f965328f21ac411c94390082107c8d245ef829629e22f4c0f70b8517760d996528bb7594c2e5c7e1087d170e14e8ab48b2314bc93d458d804612e486440bb834e16ac28a8f9f014a402407d8f9d01760e5a2c4cb2d21ad15c61b9870883cb14540f2878b035e0aec27e8d7f07121a422b1c14b2af515860cd823a8ab703e4571455780ba3c222a3c4b10f2514fe25c8ff28a4f0a3485793a48a3b19b4200851b835a2f820afc15f205d141614d858c8a0314bc7b185dd16390d067478df122723b1a196c4cd065a0d0227fc1251e1506860d088d0896f3daca9543af89720eba108c2a1042112ce2908c9e88af1bfc22b43c380220f0a0f8c5a903e1106e28a87b68603140c180436186c2106a11fc66b047d12863089358893f147c6b9449b9baa41b2246c515217111f6046851a84330a7410c4459851a198a22bc6f50d350eb67f783ac88a3130c590443f811a20f220dc36b1c75104e14687b487db003477943eb979a2ca41df8bc2878715840a0c1410b0d0e8602884cf1f5d0dee0b395fd1cd90d3e0b38e69036e396a1a4c051065a133c1a0d2411a760dc2105c20b01f9))) (q (q (ReplayFast.packedGroup 6 0xdec7234173a26606743e987cb1a5e34ac73f8f2301a7208445e8f63047102fe0438013116637b47218291205e1f2c7b080d31dda096404388b30026034c07e80bf03523bb47218a83032e2a2205fc0fd017e37b47768e430076066c21e8291205e1f4440087cb0116052c0ec81f30366172486b8f31201e3ce2069cded1c860a4481787cb011605cc76185a103da0a7406941ed9d8600ec72181950b4237b4148902f0f963d843e98fff01163ce4541852b0cb24d3c404800b124e258c0b7820b076628520b9c0bf034616ac0e395512aea390c01d819d02b70e9c1d2879915062cec57e85d3166d034e79c8a830a5619644e18808817f37b47218291205e1f2c7b187d3117a20846a98d57017e3a2a043c0d30a2e1254069940521de145c04386c1002622cc0ad81d5069e05cca1f92951106200c2f3825520de39fa0b9cee1051e0a7c5a3415bab46034e043851f002622cc069815b02e64d4c43d87f503da09741308e1329f23882130c51f26a621ec85d829117ea025a12ec05d048204242414241aaa635420f6c1111c0a38840ab8e4682230a4408841738212179c710800d1de244cc3e987cb117a1d0412e8e6882b755d4069410b88c20a743c440d3810e1b0428f801311661a7c06981ed0216056c9a9887b110642ec40181731c6e384cae08e2082e7025c120818d1e023ada0adc51f0bce38840068ee101d20904267936723de1f4c3e58627117a3d841398ef101fe196435685d324a1042e025869f0a3e056c9a9887b1102220c85d88211006017408585350d82448471b8e212142066462e415b8d3e1b042f3815b1c4200942f38e21012e1f4c45e800d099e47bc313851f04e63bc432c849f0d5a258c2e98173130107b606988b300261a7c043851f01f20b5c9a98883100604447028e371c4206f4add41118a3e2c949a9410b83da0032069c8b30026021c02e802d0d82042c02580d30d6624944938f3515c6006c1e18adf0b8a151ca94410b82161a7c02e802d0d82147c0888e051c82384c1d081c104964a9c1638e468223017429e8e891e3a01dc760410b80ba147c085929d18aa390400cc4cf0031042e0888273099e042a088d29d1aa20064258811084bb14d41a442419c423c0477041ed9c8207a478e415b8bce0f1c770412f801a3c740c78ec0819307541a78aa0813b16840e085da810f004c45980871d1651b44598013010e3a2c0978eed1c86027479c8a830a5619640648ec3031a4d0c3e58f6118b654ea064c2910352065c14e8b12813b390c148802d1dda012c01d843d0336025c3e987cb1ffe20844208f611e722a0c9a78f6f214211643af85fb057a092c9c3801b045a0ce407f83d3072a0a2427e827901923b0c0b981d118f20faa043c8b300261c2c016809d1dda06f42968d531aae390c0438291265a1f2c41088bd1ec602fe11c8f38813b0fc463585170152192482c40879dda40147214077a7d61f2c9b3401982b6042c12e8077010d004e02a8013017e006404e8db3097207b473794e310f23d8c12086992b4641ec73042418972446a0f6c013017e006404e915d00aa36cc25c950503da1afc74d41ed80ba4ffc749409d8032027400980bf03da37442f381571bf907b625c803924e21be204ed15d002602fc00c9505048201740f6809d0d7e1b94266853b1bfa394c01c8413051a17ec13041ed8a3e07b46fa8e4b00722e14a108567273615141468b4f11b223240d9814328323b2a04ec09d048355d42a2409d8a3e017404e84cd15aa12e46d093c1033a1f2c5448f47229502766fa8e4b0676105a00cc0bf002601544598019013a39bc02e85e71d260fbc9fa888310060ca428b802b0e3e50140a18545078a0902194c05500ba3a4c12bc4d1206259d2120d5a11cc1027602a805d0a7a3a4a00cc0bf1a7a004c02a870b003250142a2851704e21c84271926706562b1404e81670d7e090200cc271002602fc385802d00ba40c48a9800d1c96006440342418482095c769409d834e059c0ea842316a602742f383fd06510c362f38156817f02fc28b83bf0062457418645d1899a1c4a1b4c3690b5a0fec93e43bf877e004c05f90ef02121b0402a85d10bce09c4a0290ef0a2e1c842718ae324ce2b1419581d5013a2d4c5d581b7051e39622e8d40521de320424ec72109390efe02a8013077e02fa211d0ef28961a4a1dfd0ef0a2e1b041df85e7037a2d4cad081d4877f5014877800d099e1c62194c02b21de566c0ea8167168d02fe02a8013017e0ca41df84228b8700e4841442380aa40c4360855b0bce003436f8d94877f1b0428f8291004e025426d84170fa61f2c2f38da7104222f47b18bf917fa08e46e9438b8522170a194c01300aa02fc81886c10ab60b5e2f382258c5a003205fd575017e004c02a870b2a0a017436082251b221b7c70342258d82249428f846f0522009c20b8095156a2fb45f88dab0fa61f2c7ff8aed1b6a08949a78f6f26aa198446987630bfa0ca210fc05d1c0d02feaba870b2a0a004c360851f017e087c16b86df1b32364c081819324020b1c6d142d780ba147c6ce8e1509720b5a10fc6c103462a2410f84cd15aa12e46cc8da306f70a3c36082c7156e2ad41c583bf04f62b1a10fc02900ba367425c8b8a817f5414360851f0522009c04a8417016e1f2c258821f017e37a49f58dc4843f) (ReplayFast.packedGroup 6 0x3b5c2f38f9728ee150a0f6c05d1fb63c220f4c0f90c5a017407c800d1cee3f6c2f3805d1e124c7c0ecceaf0352065c54341cb92062c720e1c05d1c5d05ce35d952082b700640098e31010e3b6c0ad8ddb0f0605cc785850f200a1f2c7b094f920e63ac20b9cedb00aa39e40afc039247d056e718815f02b63b6c02a8e79263e3ac40d487832b26159c0cb909d151219dc546415fa062056e7ed8f0a81933f5c9284087aaea00660098019010e03240ad805d02e6057c9d4806b00ba147c6ec800d003e179c8598ff082e7147c0408e2d1bae3b5c00f85e7033631aca90415b81023f6c7168ed7081a07a2064c0c9010e22cc0ad415fa75238ba0adc05d041238b46878dd71e1201ac81787d31ffe05540ad88f10c6618a4787415b810238b40ce8e7501ee01dc7568c6b0c9903267ed80c8825f1cd425640c9810e017429e8f08810f3c2c7ed8ddb010e3c4405ac2090c05021e718806b205e1f3c3e187cb10ba007c2928573094500660098055003240c4043805d016a38747018e2f0bce06f4960862d1b2d02d603593a5217621ec05a80c91cca436c6d440c980d602e69d290bb10f61f2c7b1958b097253f4b0c8ede816b01ac02e862d1db239dc1de9228810f01548188e311cf23b6c03581bd132a48a40af8f11006e376c26885ec8033004c00c805508de082402e80871c0638bc046853d2a0a365c25c80b51c221684a948e34816b12e4011805d1c5e312c28f81a3017e3f7424285670b7a4b643bd876f1c1e15c2043c05d0a3e0154237808100d64e943e587cf1ec63e440439505017206240d180b5019236a472b8417262219bc83c40c980ee36e425c933f244645342668e7315ad02e6a82806b274a1f3c7c887c32176009c02e80550172032425c9311267e17ec37540c98102377c0ce86bb151102fe25c95008173376409295011ced021e02e8081010e14f405ace7700ee3aba043c1a30b56071429e81c2803301540098e790a5a38c403580271a3611fc0408209274a01dc3e590bb1d623d8c0d185ab038a00646ed950502be47b4a8081b3057a13fc109804d9b6e115200cc08100aa39e471880771d62346c1048019009901f6a0393a4802722cc009807d1e6e021c05a80bf1dde06947629493005641ec6f740b59166004c03e80871e6e15148ae8eef0bce02d476295c12afa1ffa05acf37010e02d477785e7034e0f4459b40879e6e021c77785e70a3e39149448025016a5482043d5751e6e39142a2869f010e3bbc2f3819b012e42ec43d93f51e75021e79b8d3d010e3b1479d85451c8a065434f80970f963d1c74690bb10f601747998d610d7e50b42588b2323de161431984551fca3f4cab340879e6e34f404380b51c8a1a7c79b85ab0346151402e8f33033a2a2458980f70a6a0ab413d9550816b1afc79d408780ba3ccc6b0801880fb004c4598087016a02e499980c902b601f409786c1287e21ec2f3851f05461e0c1bc859b148a291c5ee8bab0cea20ca097c00d035e0174120851718f618c4478407d8172021c459801302b602d40649333039601f2089c5e7088e50fa03ec07d0bce1b04a1f88831006076443d87f500ba044c0c4817300ae00c400d80ff24a6521475b41138a2e1b04a1f88831006179c02e82410656291459b812f0a6a421c2cd81131e46570476341d99bc257046de407d81d216840478ee1051e003402b86c100620a7c00d8ef1138604ec03e9528839b17ecacc41cbab4602d20b9cf1d087a158a0a0c5ab0a2e05020adc8b30026021c05a80b9280a3bb46f6803b087a568c3318ec2828314d48438ac4819303ec0648eed0d561f64ad187f504b1032636095a3019102fe3c184610f52145c74e82a3235a4da205cd15d016b021c00988b3017e1b0405a80fd017219e471040b99166004c04380bf016a02e2088c4b10c4e47ba05cc6c101fa0e2c360869f0172044402e8e211c6e3904a1f843d02824c32088c6c1124e147c0888235012e12c485d887b287e00346e591ef003e189c24f8ef082231b0455a805d02224c3415e827b158e44843e990bb104221ec17c943f07623b82088c00d03363c7205cc6c1017238846cd85c31c0902e689081110fa61f2c2f38821117a3d8c66f8cdb1cd208e477840b5aaea056c459801302e602fc04380b51c8e02e402e8e4100ae14d48d782db05ba314c62a92cb21c2082c0ff940a8173335c05c4113948e2efa05cc05d1c82015c70985a1011e1a7c360851f12c62c4c78195290bf612c4591813b046e195205ac15b1166004c0b980bf010e017434f86c10a3e02d40c48235012e12c43e987cb1ffe208445e80b9124e044c86b930d23de07ec15e862714f20bdc6368ca082273b04ae18f348173082c0fe80b91fa644c205cc1131e6902d602e824101161a7c3608cd70cca2a2458987cb03b22bf405a81cd0396081405c8b2916320b9c585821d06fa434a0eccb3712c6147c2e685d30b922ccc59d880926aa3d5c32b8f351aca0a242c282db1eda126a0adc173017e004c45985ab03460714aa881c7253a1a7c36083a7074a1e64327827b226201747208241038e0e9c1d2815b0f32076429a90c308ce1eaa0ecc19d1e3905ceaba808701ee004c45980bf02e607646cd85f11c09076636089270cca1f2c7b1825b068219648a790791cb505ce07b86c103462a240b98e051c6e)) (q (ReplayFast.packedGroup 6 0x3bc483d8ec6850b0a141fac517067f069c93a4285a1fe0d3c0ea86bb0cb200e484180e925321b4c4c0423d888239a20f4c539041222cc11e81e882fb14d4421828502fa0dd219bc8cf0a8908f611e805d048214e419b833f1e6a003403087c71e650cfe11e8337067e3bc429a805700ba090400f88f1099a147c3198b23020e179c2c28ec72c7e0d5c88595210336233c791433f867e0174120853507b71b2428243c7ab2a2c8a19fc23d066e007c42181b3067e027c77796210bce3b1446781d10a8a066c11d87d11002449caaf433f908606cc02e8241003e14e432c80610d7623c426686331646161419f8ee1119e19cc074433f852640643af86d320150cde02e81df066e01747ec833f25be3cca19fc05d003e1aec06c824103de0fd478e423d8a72391c1368e2100c20ff20f4c8b30a7208240f4833f047a0c2e7478ef1037a065ca5d423d847a14e407a844a847b07a429c80f51b0a017400f823d1d123a3473f84cd0cb21aec14983d3203217ec3af86d3222e2ad418587ac847b00e411e84b107b60f1c35d8eef033635021e3c039078e0a4c8418eee878f40bc3e58f63078d0f6e77083db0a890f1e1e394fd1ddd0f1e32c86d3078e2ad211ec23d1ab6357c777854511c2158219fc539041222cc0f4833f25be359c02e8f351d1e3cec20383ef1e45101e6b3805d1e6a01dc13d8ec6867f4b7c0f4805d003e0cfc6458e891d1a1aec1fa8e7f07df13345bc95ab080d0cfe0f4805d067e35847998f5f1d8a09ee2d581a3038a09ea19fc05d07de12c419f840d1aa206847af8ec0881b2de4ad58407094e3d7c27e93291971101e0d695a714e6473a19fc3ef096214e42038d311ebe4bbc75b81a3038a1bb413dc2952202068cad5837311320a0c13d82d10e120cfc1b8440784d60a4c8a083d287eb1964149966087df148435d83ef047b148400f823d29da0a4c43c887d1a5e34aca8c41e99c0a391c1fa81e907fb361472241e983d238821face0500ba390462a84cd04d60fd40d183730da6587c88b93810ede1c4438443f59c26040c27687ed0312335c1ca82a908ba1e0c20343f180ba392a03acb23096257bc03a41118fa642ec45e887b18da0444a7643ef88ba51a21f5cf5f1d990f4ea4c902e852f3d7c14b80e921e204e68118ee505a604e21e8c643203102d629c80b48797523c70d43c78da6007c80c92af0ebe17ec3d6830b222d04be39b812e827304e40ed43c5833248aa1dfc4d72222123a1d8d083074314e41c5c6b9003102fe84185390d7202fa16bc52305ad0df602e8df686f703a40308dc286d336840308d9483af14d402b858503ad0d2619f8708867746b43d543379e6a3f647784265851a0a3c7274001a78e00b41d38001066e09948ee4329a4be552c16bc5211cf90a8e14682910a8909ee1d38286825714540d1812b06e62ec48bd8575241d09861488fe084bb034c899425b85220254069c7d301a61f2a12cc5fb2139095614690af012d08e60d1917a846f0a34012819d1f0d087602e8f328417017473b41a1835a16ac1cf81a1265219a444c41ff83fe408a102c0db185d07fe0d9839f01620af414441fd9ed64dc20f6c523246107661e5868282cb2ec406d415b889a3a3a0a2c4272389050658d8096803300640098f17017e0504056c013003202fc78b80ad1dba082418c81451bba3c3468e8d2102b607d4759415b80ba07f478940ad9e2e02b40a0c03300ba49e478940ad9e2e0c6478690ef1bba55d404080ad291e3aca056c023097211bc01c851f22de159c78d933f22d221447c88f630a0221f405685c927a102fe00980191e2e02fc76e805d1e2605046ee93a9028b3c5c2f3831903b23c320a0cf171fb63c34818805d0c5a3c4a05fc01900263c5c02e8f1327523c5c719851f06323c340a08ddd2a0a55d405f8f5f1d6502fe0408e33004e068c05f90bb2781050602e853d1e25006600c926d010f004c00c808702ca056c0f6814503fe375c10284531a1e0502102c5e701f631ac57141ff8bce08242278e75037a07f46358646828b004c00c808702ca056c0f685e700aa051407d84cd15c62b4c35d84b91bbd051602a846f00260064043815b02ca07b428f8209028a07f475c95811cad05162f3851f093206f4312808103fa07545a98b550d763ad40cc810324023404a7987fb028a053420e857e83fb189428b84cf034e512c1b485d083db3b5c02a820903fa03ec0f641fd99a6189424e416582b63b6c78580551cf214b428b846f1a36082478c86592af23ac40d385d082b705940ad8165001a179c02e8f091cee06f49608dd91a261c84562871682cb3c2c02a8e791e223b6c0de8ebb0fb21fd428b94f92b423ac20adc0550aad021e8ae8018805f4c3416d80cd21ae457c8014019802608240ad8087003238740178d9702ca38b402e86031c5d059602a84b901730594701402f87ea187470e85e700aa156a00cc08702b60064009802f017107660de92c0817303f40ec87830172143c2b984c124f216e4007856509f63e3c2548585094a1eb422d8160817307f42f38ae715c619ec35d8f971e1e02e473e41fd9dae07b66e384b9099a3b7c35d8ad483d300e41ed41d980ba03f40068dd90bce041c0ec402f810e056c00c8013041207a402a81ed03fa00bc2678b230b0a47bcaa9804b083d07f602a81fb8a3e) (ReplayFast.packedGroup 6 0x36043d581c9235a55c2128d04900e1072e28a829b010503b694381931b2502e67a38db480e300f403880b92b4636e205cc0b9280a01c205cc03d180a300404385390172371c07684b1024a147c2f387fb0af22c8c0fa8da881db00f405c93911b8d02e6038874700e2020401e808708de03346d485230382064c05c91931bba19646ef40b9807a01c40d58c070a7208246334071807a365c0388dc701720e8455e40b9807a14e4038805d1bb2371c0438d97004e301c1048ddf2c4236e405ac5ab06e614543bf95f708be1b14145868b022d01c6043803d1b2e14e40389505007a021c6ee853900aa36a41d0805d1bb2009c0458c07180a300423782091bbe19647cd8db907de068c040806b0236067403e90190f961f3c54585ff0bfa1d849aa908d070a16743794071807a14e46cb8c07010e082402e8dd900e236a428d8081025609446dc4071807a01746ec85391b2e301c104853500e212c40e54071807a14546ef8521010e1dfc5c78bb10d7236e43528540807b14e405c80ed0032021c05a851f09721ae42a0887d0f8609b42c6802322d21c6c2b3805501f613342cc8ad702864e9c038803d27c10ace040806b03363b72136c0ed0a72021c05c8055004612e4104826d0356147c00c86b922d215042c6856710f217ec8b793130b7a3d8c3bd82b30fe6566405a42b3990a44e4656426d81da14e404380b9004612e428f80190d7245a42b3939b0d7214e402a8023097211fc16b82b30a820ca443c887d04da01ac7b187c30f66348499740b58a72015402e8f131cee02d478a42b38a72015471a8e33016a380a136ce0300d60c620f4d2e32c0502e636280b90a721dfc28a820903d237542ba856f23ee3dea0f4c5390efe082421293fd1baa4e3205cc0ed0a3e021c25c82b304da07a405c8e1c83d31dfc01184b903d21ae42a08b9f065109b628f85150efe2ec40b28e0304da3842159c0ed0a3e017404384b9056638bc13d800d29c6179c43d853f21760a2c991868903361e2c040427b8a3e059628a877f02ca09ea159c0870a6a554c29c851f004612e4104877f0566159c2b7857522d256b41bf86b90dfa4712159d5530a72082423b427b897207a49f7932284db008c25c9139020607043ec84ed17ae4f5a0f6c38d21ad049e3e185670bf61b149d040ed81da3c9409340838d9a1dfca5e86952aaa37542dc85f50105049e6c2812683d312e45c7412781da021c25c85390412049c02e81e903da392c08394e31d9621ec85d932303360cda0f6c05d0a72525c0308e4c83d314e4104808701da049c1d784b90046538c43d8fdd090a159c43e87c30bf61b4c9d04127875209b400640ed810e14e410480ed03d2049c0f6851723d60eba108d125061208420f6d2cf0566145c64086c922d6110a093c0ed0532021c07681e9024e052c01884b9075e538c2fd887d045a1f0ca9b4127853212e423781271cde00c4acd80e9011e1684a948e7083d3021c2f180ed053203b428b8127006249d4acd82fe824f145c0d592f281db021c25c814f010e14e410480ed024e38041d785fb00ba2c3c70341278bca383432c8c37097211bc02e94ed1c0e21e40b8827b1bfd03b604380ed007212e40f48d85024d07a601c84b9016a49c47144127a4e2389a076d2df010e03b4234961f0da61eacaba876f235a38fc9768835079503b605a84692c3e1b4c3d595750ede46b42a292ed106a523c70c40b58cb21aec29084b929da220445e882510f23d8c01c841501be1ecc97c911d024e0e0416582c91059021e0f4808700ba376405a8dd6810f22cc0f4855703d222cc0f680ed010e3c3429c82091a1e14d426681cb964616040e540879e1e148468785390cda31ac1b48ed70bce50fc43c808710e2224c47885790c62177c5628eac86d314e46878209005f03340d5802e83db03b40f488b303da205c78641ed8cda39d401c85170762456c76b40ed916607a429c820901da190478640ed83d222cc2ab80ed099a2c8c2c2858111e218c431986271e1e38b46878d0d1a1214e41048c6b03da0d265bc829d069251ea0f6c659003e020403583d32032127c38a876106d1072e1c4845e81db22cc0f485570a7203dc0768f0d0a72082432040ed9e1e14e463586590cda39d401c8e2d003e343c29c820907623b5c1f7808100d601dc81780ed033a3ab43e581ed034617240e5436988ea11ccb1b43338986129c22885f883d30ccc79281e925e20ccc28b8df106d2584c6f743699b5a43fc6e585e70a2e1aec32c9435210621e40049079067e36f2199c1e925e20ccc1a7c05d1bd50cce97881e90a7208241998d851bdd0cce6f883330a7201847ec8dca866736146cd80251b5a14846f786bb066604d46e54333982a0ccc14983ef1bc10cce60a827b119236f20f7c0d903de4432142c05d1be9046e149811a847b36441b48da283d307a479281e90a72082411e926d050a017474442858a720174142842d1e650a1602e8f3500721aec87f8430847b07a429c8209111e0a1428b823d1ace3a3c79d8039259e3bc40a586c903ca179c1e28f22847b0cfc87f834f047a148488e87d90fb61fd43e18021066600e4266814b00d2092c1ff86c924ce07940a580390bce41ec91581991d6d0cce01c8eef01d20ccc0c992c51dc10a164478517050a0cfc87f823c850b145c87f8285067e))))) (q (q (q (ReplayFast.packedGroup 6 0x52fa041c2a3082d003e05c800f06fa020ca2280830172003c02e8c1d0cda100405a86c503c902d605c805d001e36fc6ce80b50d3a003205ac05d001e02e40418c1d04f5020e05a85ab0106069c7974083816a020c35f82e1001e017405c8de30cda100429c8d9d051a2f8c07e81d2816b020c007805d0172378c6df81071b3a02d46d782c726b902d604186bf00ba378c9dc81130019003e29c80b5017603b4558800f258a03ea007c00f017202ec619851c801f02d429080bb29ce007400781af0f1614641978c7d0bf61ae431b90c909623e3c27d85be817702d405d853901060b8407680fb1f2503b629a9553031e02d205dc0bb016a06ac04182e10a3219b42008667054e0a1c272842905be476c1b6812b2c0616fa05dc165016b02e405d80ed1b46374c05a8de903ea36d498f94451b8902d605c80ed186602ec6e98da300e219b4200828d274a1f4440085e72b8202d46e240ed80e202ec05c810717d636540fb80ed1b32179c0ab81e91b2107de05c80bb020e3654ac2807081db01c444188030bce055cae08d911b2614d423640bb817219b420080ed1866146c05c80ed1b4601c46f4828d274a1f2c05d8db527d62f8c6e240bb8cda100447884cd01762c8a076c0b90cda100407681ad020e2fac5f041f5aaa607a629a83ac81db01c405c866d0802041c5f581f51b220b1c0958d991b2603b49af41d388be1b14065868b1569041e333866d0802032e3bf845f08361b143098609051637543f9811680b7199c02d82871f023e8205dc5852aa618cc36291f48173032c0e980b9007a041c0f4805d05c2003429c82a7017641ec76640cb83a6032c01e41d3817200f408381d283d3074c0d5805d03d235ec11e41e9804612e429086bf279216348b4887b0bf6159c7ee832703d1049e33381ed054213eca8d960303462f940e28011024d074e25c805d1c9a148401186bf22d2159c2b6858c817312e414180b907ee31f47c886b910fa50f205cc28303ee02e401e82e1004612e429c828503a6121c2fd85150cce0a9c14c80bb2c050a6633394f683a712e47c88b8510fa074a142c51f0506008c25c81ab050a15048b4887b0ace3f740f4c1ab0a2a199c15381e921950a1635c866d080212ba141c1f70172041c01e866d080231d47068b85267e159c23b41f7897219b420081f505060fdc7c8887d03ee1ae4a1e41f7835e0aec3c5869103ee1e1a141c1f52aa602e4083827b1c520cd41d7427b835a08f633684f8831f19b42008479031d07de02b85352aa60e242ae83c683eb14d40f6d3c7224a440c1ba41cb8cce08820c7c5352aa6145433382a70d2e566424640cb8a421afc065858c817312e401180b90079059629a80cd03d9041e083803d00ba008c25c853902ca0a340c78f29065e31f42fd904b061d063e14584b92792063c43d4165820e072c0b2800c839740bc85d887b21b50596083853920960592093c2a1278e44948ee8325180610a42224107807a12e408381cb024e0a340be8e87288a0cbc06d94ae824f072c01184b9205e1f2c3e790bb1ec61f0c43d812704f6074ea718e7083970b8401184b90a421afc9e484b30b1a21ec14585fb0d121e143c5866705063dac7e44107807a14d40e581d3051a147c0b28035075e041c2fd832f06ea16ac75f41d3897219b4200846b23f5072e01e802309724f24259887b0516063e3bf868882fb008c25c852302fa4dec20a887905c63d9a0bec2e505de252c4734127a4be13a48a640b98a421afc9e4858d22d2049c43e4071810658c4038408380e2020c1fa80b882e71334256863114e6165205cc0830b5601741288071007a02e46f1805d1b3a00341be86d30a72074c164828501ea0a4c35d94728173020c2d5825100e200f404380b902e6179c6f485211b32009c2d581d30a8a1aec371952082e714e4043803d00e2094404185ab0172089c0be80f502e6063c6d18da10d76179c0de943f10f2220c7b1880326fa0af414a826b063a10d40cc81f6831f021c01e853900e2094404185ab0172089c0be81730a3e03d40cd93230fa220043e58f630336179c0de86d3052a0b2a0b9c51f1b2236d46d980270336179c0b9417d8a7202a4421823d036607440cd93230fa242ec400887b0bce50fcaaf86b9224d02e66ca8dd31b9202e40e98dd0817305a432c82930d7612c49d2826b0fa63ffc8a08680810714e41048087007a01c4128817d010637246048c0d1b7607d427940839e4a075404180e91b8a36940b385e7081e370c35d86d316a5020e792851f03aa145c23782990396063c041829b1bfa36d405c81b50bce55e443c8b450ce250fa14dc18f0a3e11bc14d81030bce55e490086a929e50a6eac08db28397147c2378da71ba6059c0c991930cb2020c6e8417d8a7209440be8071007a021c237820903960c8c18c829b05ae36ea191cd931b2a368c6d0808f0b42179c5df429b88de0c640ce9323217621ec14d8dc50fce370a14dd3230f961a7405c426d8a2a020a0bec25100e200f4043805d02fa0df4006826d1b7d05f6054846f0a7205f411e8319053637146fe8b2702d2147c2f387cb096221c4ae58b228633022c6e98dc901d2374429086590b420bfe8cb936685af1a746f442cb816207dc15e843506450b2629c837d00c237d214dc5390d3a0dea136c69d1b3907260d184690da6) (q (ReplayFast.packedGroup 6 0x3c043805d00ca1b0429c926d017200c4a0290331e3a0fb42f3943f087a220c4018562817323c4032800f010e0b843368539003218dc5b44073801e021c02e806500e6390489f87d3117a3ffc148801f00ba352c6a786c10a3e3cd432c83d301724d3c160871501be127c356847508e61e3cb1b4073801e021c032866d05c214e403980f70176381401c80bf1c8e38847028039018a12c4291808d18aa314c360866d05c219648a782c70e0a0484a3187d90c4e174c2e38833120e2444796865107de17ec34f82f2818b0c0c72340bb80e6003c04380650d8244fc3e590bb1ec621ec07680c5229e02ea076c00f010e14e4170807301ee003c0438065227e03b43e58f631d1e35946b3851f068244748a6804d834616ac0d982bd0426071402640eda27e1f2c7b187d3117a3ffc148805d0d82148432c83d3269e453c3af87151912322c0aa80b9057a0b046db80df01d902e614883d3227e1f4c7ff934f0e2a22f4410805d0d8231b417b824d01bd01ce039800f1c8e01cc007808700ca007c05c851f09b6179c77840b980ca003c043913f0fa62084148801f00e614d402e82410d8219b417085390a3e510425891ef015a18dc31f9605226202e415e806705ed02e605c8835028e439205ccd650f9e423476380db0206047c2b3859905ba0572039c00f010e019436082e10a7201cc07e930d057a02e4710943f110222f461d8c6c8173044489f407380ca003c04380b900e619b462982190d3d01ce032866d0a72003c04382e1017202b462986590a42015c29a86c1020e12c48f786270c7e01cc0f382bd22620ab48d781b31c26086466b8949232501ce007808700ba0904032866d0a720b8405c80ad1126161462984b123de18cc22a863f0c4e196429085350d82019c0398c6d0d5a0af4173878d261a44c415687a70402384c3af893912764812039d1ef0c66314c02b853500ba090445c839900e647843af95ad0f4e0cb496591ad072616647c492a90672159c66b8002820f01943368539001e021c17080b9015a224c62986590a42017412086c1279221ec4408399117a47843af88f10b0a189c31980ed8d5a115427340df8df650da05cc0650cb2148402b8535001e021c360801f227e0a44b0c90190fa602e408840c5a87e39a205dc30b1c8d02e6258875f057a22f48f780c50c4e1562032c1cb001e017403288b31e6502de1978126816b0a843338515065e1a5c3c28fbc8147548c2dc409d8a2e1fac85180a280fb19f48e14065801e021c0e580650802180a038c619066501961708539013e004a01ec0ff2b49003e03880b50d820274170803d00ca003c29c807d016e33f46e9943f037a179c44188031bce56ec6f440b7a2ba01f601e8065013a01c402e8df7186630c405a86c105c2148c054800f0a72368ca8280270522124405b84db0f96179c7b08dd323be37140d1807d22be17ec240959907de37a40ce8a850aea29cc1a183a708ae47c441a8f2d0c7902d601e8065001e37f204ec00f007a14e403882e100aa01946da403d80ca003c01e809d017202d404180ba816b02d401c8083210638a205cc03d013a003c04180b90177148c36c40b9807a027429184b9001e020c2a088791ec644740d980df028602d402e82e10a72541405c9139041e068c70a40b981062e1499f856709de037a05ac0390a46008c25c817d04cd02760078539007a0b8402a805d004612e403280b519fa027405c800d20be02dc703803125220bb205cc53900aa12e42668c511ce102d603284b9004600f4007853905c2015404e851f016e4574706409d801e14e401e82e100aa019474d408385c214e435c801280cb019428b807105c2003c29c808319fa4efa041d15d00c901d60eb807480cb020c032800f0a7201c417086bf00aa02746c88d95037a2edcb29409d801e14e403882e100aa1afc04180650a42009c04e82910cb2504426d87d30f96208445e8f63104a02d416380d32ca60be40f58bf8816b179c6d3409d804e003c03886bf0106019429081351ba1020e032800f0a7212e401e8d1f27920b8402e887b01fa015485d80831c0e40e47004083a00a0602032c00f0a720944170950500ca020c94e809d17d6068400782510a720b84a8280650106027402a8d911b4201746ce86bf17d613341b986590b56068c0e2929d1b320a3c00286830ebe2ec42de915f09e213dc2ba8e0f0e1247c41d38289002a20d43a98f8e813b1484013809d017202740d1929d0d7e003c61681a1058e0a8c2a293a50a4e1f2c21a8f630bba084a04ec0270116068c02e800f0a720b8402a86bf0a4211bc6d98bed17e20a4432c941109b640643e987cb117a4d5403e87430bfe17f42ce849f0b8e224487c88a5058218ba041c00f04a214e4170950500ca015423780831b42364c04e8d90810714840138083016a02e6a0884db0fa61f2c45e8f6311d2174cb2940b581060b1c0078dc301b64d7a041c027001e14e4170805508de36cc6d28659023a5042032c05d0a720b8402a86bf0a4211bc25c80231a3e45a42b380b50346020c7038e0b099a16f448d8ad515a654a43cd87a10b8e0192041d29d1a3e008c25c853905c2015435f8521010602dc64d81a0816b12e49e4887b217621e468f853905c2015423780b51c1615f46ff40b59a3e008c25c853905c20154290823b016e) (ReplayFast.packedGroup 6 0x24002802f0a72017478981df04ae0014004804f00ba3c4c200813a809f001429c800f0fe2002402785e100e202fc7494071809e00bc00285e7037a48fc0439638809f00140048c0b017e0fc2017c0050a72003c3f8802f009e053c038928b0009013e0178005009e00ac0709107000a2aec006404f801200bc00291071c4d00be00480050e163b72007c009005e14e404f800f00670b84009400f805e00240198e45000a017c29c83f3015201747998051009e3bbc26785e7037a003c921404f801200bc00291071e1900ce0178009006600143858eef00ba3ccc2278e8d061a3cea019c009005e00140158f0d01c22aec10e4009801201ec04480330d822ab2019c009011201ec01980050a721fc40278091015a18b405f80f8815b0014138805d1cee3a540cb805d02d212c488b96310bf63a0414994668113002403d8033000a14e4048800d0226095a03dc07b00120314044407b805e0024044805d009e03b41208005009614e4170870b0212003429a84cf1f1e12a42c08585005a02b413886330c6218dc1a4938700f61c8c11940ed800a1c2c0178e69018b147c2884089809e002401780050a720314267808901aa1e4c0fd4089800a133c0178e750a3e022473485e7004a065ca9086bb1d1d0316027805d005e00140c18e88809f00240278005018a02a404882e10a7203b2062c523000a1c2c289404f801202a404880050a72013c06280ed8e1603e431640c5800a013c05fc05109a204bc016871f04d20a54ac78229023a54b2027c00900ba02a404880050a72013c3858ed901f20ef405f404f800a22c4004804f01da031400685e700ba00bc002958f251a3cd2076c00900ba00bc6a8800504d200b414582931e3a0e1c5bc958f04523cd4a878727004a43f400d860d018a1c24006810f2c423b02027c16909620014134802d052a563c114861b0c1a09a4369966d1afa3d3c02783b70465002607680050012041c22784bc820f0444004800501da14e40a38106822304d40768009000a0444093844f1cf9049e00480ed026a145c14f80052cba082a088c00901da04d409385390a3e001432c8111028f1fc425e413b80561c7c2688051025e09c41398c4d20821b6ca96813b240e2c0484584fd073a426a09ac0ed001202a425e80048257145c83a4127800a1c2c006844f1cc9044601780051cea113cb148f092ab63ab2076c0ed0013001429c80090fe20444385903100ba049c3168e06824f14e400281110e16002402e90310c5a070c006830d1c990446002853900121fc40898005024e044461b811d043d04460938005005a01740888e06824f0014093813509c604ac0288146826b049c154805d037a02342f380050a3e11bc35d9435177e420c43c85a1006e3d8c05882bd09c604d40a3c12f023904d68788e14824f00140168127022204ae02e8e4c824f001435d9083006e019487b411d805a1c7c17088b12a1e49941688db682270314038d631000a044c0064009805e001428f80331c42179c00483a11c5a50fc02e888110f2220c72088bd10e2200c2688e470cb202ec7028b2323de15e431385df0d62384c15e9131036616acadd8e3703520e7c3c185bf09ee0a22004c02f006638842f3800501aa381403881bd1c8e196435d9435210621e40048f6302e24df470982bd102a044e016811180ca1c7a083c6c1000a1c2c006943f1106200c44088210bce017401794051e3a4284ae082bd1d82069c1e740ed98160012062d1070009021e01b967680eb3cd40228e8e80e715d48e54071805e1a3a032c269005a563c14a921680671c2c002402f9fb6001200ec24b05f5003e0a19638800b003c0398005069e003c0398005181e304c03280871be200746d6802f04ba366a017c00f000a01cc0438df1003a36b41868dcb035600cc0078073000a0194043801d0d8237c46d6830d1b9606ac6088c150a2e0cac0e682f2803b003c00280731be2148403286591822305404386c1003a372c0178d9b052223c40aa86270c661154012913320321f4c3af88bd0ab1007602b85350a720194336800f010e0b8400280731be20064a0085790a42196436085e7287e21ec44088790732208445e88710bbe36f40388d9b055a0a449a782bd003a508a038c00f000a01cc2f380570a6a14e4032866d010e0b846f88019280215e429086c1287e21e443885df1b7a16ac43d83990a2e0f840d3828f087500ce14580310fd5007638a80c4800b00cc0078087000a0174032829100e6007460b8c1b06fa36bc0699120803b003c043800500ca0a44038927915ee00741a5407180e630c43014033806614840764033800a01cc076803300e20624a758607250d01c60078087000a0194148823528ce12c42fd941c806700cc02e807300e2179c6e6407182120014048800f010e0b8429c80fd01da019429a807506e601c457b40ed80e630c402e86031bed00ce28f8032818b003c043805d00ca0a4436082f7107631b2019c00f010e01942a58005818a01cc02e8d9d00e60174032800f010e1b046fb8033001a58f40d58daf1ffa0a2c0028573092d00ce2f3807300ba37dc0328033001e021ca498de3051e48443f240c5911e01cc5f3860281773d8c23e409d9b560b1c6f44073813a22cc03940b9910e15dc199409d806202e4007808705c214e414f809c8173))) (q (q (ReplayFast.packedGroup 6 0x377432c804100d602040ce811b0f961b444048aef1bb205047cd81b30bae17646dc883521ca05dc8d683c316690106008870b180e01043e58152808300443858ddd013a19641e98c0703be1b9c297846f1ec654ec6dc8509035a53ec0ff4011813a009418c8011008202a43339125054207f402d88c303c2036c0ce838283c3010489280a91ed60b7c1ac836d002207f4150805b1186199c90a8cbb0e164c8c3e580b522f63d1c0d1813a8023010404e870b0152078417893a50f9608147b1807d1bc6594c008819d0366439417a41e1851a0a2c020870b013a02a43339125197648547b582df06da0d641028de303c206248bd80b4840b1c2c04e944501b6078499182f50f95010604e870b185a01046fa81e105e2036c021c10b0545010601280e1013a1c2c61681df0802010415180430fb242ec0a9d32301d7042c06d4043813a1c2cb2981b320a60812020cc2b184e0b1c297846f004a02349d287d30f961f3c41088bd1ec6423417c94791eee594c20894ad006e001c02180411092230c402882f0c4e1fbc35886b50cc2054c32f930b01d6067408f41e183c2407a04ec09d04b2441cb2383d284b30274054817d0682377a04ec40d080e591c04e8de9288a431c19780db0ace096204ec4072c8e10343338509051a4f0446487cb1b8a3d8cb32809c881b101cb2684072c8e00946fe94110f963d8c148809d9bee09d46fb8ebb0366011405491371b8a068c8729023106a0f0c04e91ad033a2be2203c70b02f9100635c8aee81c31c2c070817c87ff00ec77096471bc10ff6176804904310fde11e82ad00c20b221d9c0d5043a01840be42af850a01241f64255836616220b7c19502de05ac1d981b3228e0952067c0cf055d0fd626985071fb603cc2a743f3832e40149a887cb1ec20bea1f7cfdb047a090401090b322f10f9e28483ef01e6154a17acf471b7d02be7a680ae825b008ca0887cf0f861f2c42e8f63052200e4046852904ea3aec99b82c3057e04b4011846f03c6217414884b505ea47ec9b783e72c1a093c8744331896a14a401181032272070419887d917ae4b1a1f8c1df16dd06d6081818b036a18021f7c4df282d0f8e1298b8c876b06641da4205840a370a1f0d08507790f6ea47812e87a71c2c07643cfa3be3aba1e3c03502d10f162379298877b16ac1a342578a124cc2128cfb7012d034e0b4825104ae084c0e680d3030100369e39125001a01f2191ce21004a0c8a1d8d31f025d0ebe35e82c70a5e10f414781bd25490ea6120802701c10e9627086ae817721cc05d43a18a1a56821ceceb728fe3b121cdc2c7006a124a09cc13910290e4e29884a723a2004a05cc4bf0a6202e45d0438d85263b8a1c1d329007502c63f080b0834b069401d437d8e1607a21bdc85128410b3e6f58de1004a407c14682ce86d300b403ec66705424f1c8929215085201f2192c02506490d861ca964480671ae4019434f8cce0a9c8be434b8d8e185c33391ba869319643f14341829e12c4917433795ca0f6a0f7c3830905035e06b81ee866b1c0422b433386b20d820bdc5ad02f509766a78d4b04b908b65bd822c86570a4c249432981b6024a179cbfd17f2374412d8dc681c303b407082f304b60872193d25507350c966eb8c0f1826096c6f7432399be336c777825b1dad0c66a0887d30f9622f405dc52f01750b3e16787d8861f1a342aa427385260262132c27300034f1c1d28000800b0014132430d800a2212185c0052a9d0c0e002958285f70014a9f42f3800a307a177c00518410bb60028f4285cb001461242e3800a330216bc0051b0500ee002803a8597001463042c9800a3942156c0051c9d0a6e0028d6c853300146b54285800a3bea141c0051b0d09ee0028c9484cf00146b44257800a33aa128c00519dd09060028d9e847b0014712423b800a385a11ac0051b1108ce0028cf0844b001464b421f800a1b0a10ec0051bf108660028f3c8427001477c420f800a3c5a105c005097507ee0028f0a83ef001478c41f5800a34620f5c0051a3507a60028dec83cf00146a941e5800a355a0ebc0051e6d074e0028f30839b001477641c3800a3a2a0d0c0051aa9063e0028d588307001479c417d800a37ea0b4c0051db505960028ec282af001472f4155800a3b3a0a3c0051da104ee0028dc0826b0014764412f800a3ac2093c0051e7d04760028df2822700147244111800a3c42084c0051add041e0028dce81db00146ed40e1800a308a062c0051c8502fe0028e30815b0014632409f800a3a62044c0051cd9021e0028c9281070014648407b800a3a42038c0051b6101760028e08809f001474b402f800a39e2009d0852765003e002870b1db5001631d8004801b0f8c25b822880133c74a228ec0800b001429c8009001e1fc401782e10e16017400680912062004c3168e92802700bc04180130a72001401782e10e16003c006809120620ef484140138a72001401782e10e16003c006809120620892006c009000a14e400787f100ba10040068e0b02763a4a006c005002610bc006802f00120c347294013801a002401785450332020c2f3943f037a41c4837400d801200143858e270a72001401782e10e160024007800d0fe239bc2688efd058e0144009802b19f2524c2a2935d01d22b148b786312b32006caea86450b160ee2017c00f009e) (ReplayFast.packedGroup 6 0x554075c81501c3019492140678da60542021c06701c21f2c7b18011008653f40b44043807203843e58f6300223df402140e180ce00448179005078d019e03388b30022057c0e6406780220244054805f01ea019c0af8d75042502d6b18803a80cf02a40a7801102be0a14297865904d60a5c14a846f00220244054805f01ea0234181803b26460a4c3e987cb09262a9c7ff8809057a019c2cd8295063a0a0405a83dd14fd02d614a8fe3064229bc18e84f70d720e3c03984050d010136b2782ec808753f4142401191660042009c4d70a1e507c2b985fb0c16186463f940f0d09004605a9049009a14bc009801100321ae407082d7041e0b1c7af849300860552070c0130022017c04880a901ee013401c81df004a2e4432c81eb1ebe04bc0d1810b00760674afd8a87061a2a2a05ac0b500223d7c026801317c6036c99187cb1ec6453c96f812e816b004c0088f5f17c60592026c0130022038400980250022013417680b50f9e3e4411a82830a2a53ac0d1917b17624b8c0c187730ace29cc2429599096a049a026c013046a0094026811b012603ac01d40e19ebe051a026c013009a03c4070818281e3004c0089049025a07da026c7cb1ec6004c09380132092004402f8091015203dc11a82831ebe47b4557804d028d03860088f5f29d6051a05ac013016a00ec9e0910f030502d60098011288a090c06d93231ebe059203bc6ef08ad0106237843e802701dc020850900264b8c2b785750b56068c0e294eb253a345468780b527e60f8205ac041002653ac03b8d151a1e1424971856f0aea4a7426e9085077a43142a485970402083419d883480ef01dc020c013253a01040a040778a12004c9718567034616ac0088d1500ee12d491e819d2962020203bc0130b56068c0e2850925c615bc26e80770b0e345405a81b3106a46b457c819d073e020205acd130a5a00449a8819d0216020203bc50925c615bc2ba929d0a6259942539084802700447af850903be036c00985670aea15bc2b980770dce02d491e909d096a17ec68a8cad1d5e14c484295990fe60d1a05acd151d5901de0208cc901c1004e0088f5f09ba31fc03b80411992004c05a85bd204213d203bc0111ebe142426e807701e216e43af93fd02b503c627d84f501e24bdc75940778022036c0bb93230faa11bc26e8f5f00ee14240a990f3087d05de26e80111ebe05da0adc4dd00223d7c0ad8177a16a48bc756415b80223d7c0a98d151d65054e00880db26461f2c42e8f610faa14b49a8846f09ba3d7c03b8509004a412432c843f0b36175c2dd9337035a0f3c03587570d72406203bd22f1d69004e3af84dd18fe00447af8041016a13ec28194170d724bdc03b913305221f4c7ff86870bf64eec763812d1d9a383c00941418a122ec40a0877f00ed050628492e30ade15d42d581a3038a53ac5d8801122660a443e58f63155e06cc41a90e5235a1d540a08af9168606741f48d491e4604b484296651e51050600a856f0a121cdc9f983c314e60ef42fb88c2816b00447af8509015203842dd81ad1d7e0a349fe8077002619a405a93b3025a3b32070c0db0022159c2b980e11d8e48f425a8b671d9903862b380db0a121374012807722661f3c84680e1028216942d68ccb028648ea0a0c0e1035a004403b91330f9e42343e58f611ec6159c06d8039004a050408184eb023e06cc0a1934c828301dc2b9814100210386008807722661f3c846857309ba009407080131ebe0506763812d2b563b32070cd490b5a31fc66581430ace23ca009c0770a12004407081410aea15bc3f980128283137403b801101c2142431a941481c30fac148812d015202d685a815a80ef004407082a3016a363c6c6850903464b8ca7580770ace15bc79d889926de599425a8f4081c3363c0858011016b3d7c7694077a5c653ac2b38f3b1fc24dbc2fd84b52b323d02020c011007200945c88f7d0fb242ec7ee804100ee40bc0d6850905c20094054828b016a4c8c06d8bb125c62e942b3848b0bf616ac8d4952b21e102d685a84dd002202d40858f5f1d8902d66b0857318fd01de020801100723df43ec90bb004a51141944041802200e47be87d921761a6c7ee82c7004a2e4429782e109ba02a42a2807701c201049918d2d1a624f1c8928429096e0b7c7af83591d6e08e405a40418516142426e8011004a02a40c480db172a2ec497187850ee6159c2b781410082122c25a85fb02a61bdc1c98d3282a7142436391e482830b846988a7302824492070c03917123df203bc50929d615cc06d93bb18fe4f2c30f860f051644b43f984c50b71010601288e718c61f6485d8fdd167e4c8a008c0e12c8e01dc0a9804101c200446f88d151bae2d9c167415382a60af400880770082511406d935f1b79054e020801100ee37c4070863902a6036c6de83131bad054e07886cf0b250386385801103d201de887804080b700ec0d682170eee0c5c2d383be80830104008802501c2016c88381e929d604ec2b9939b00ee00ea02dc041004a0384883821c8083345402d80110082591c6f88ddf052253ac4648dc480b70104b238dfc80830044b238d15064a134c008922f21ba0c92008d0490022010404e805a828307f4250409d81b606742af405ba6461f2c7b0801100821c2c8ef8be31b710106385801107a60274297846f011a)) (q (ReplayFast.packedGroup 6 0x1661ad836700b20cb204ac85d1ec611bc000808d0046453c0f18c731c9a14a425a933715523a7c7b4936b025221bc1c082c3057e469203cc0bb115901de01c82c728c501d604b8f5d269d0196248933b0691005e1ca91ad0f5642a43d14011a1c20c546be4009a6ce065499181d68003024405480110002002400b80010996002201bd09d204e000a00cc1f100e61c2200bcb09002d00260088009006e3bdc0088009006e006477890b50001006601b801900be00240008011012202a443f84b501e63b7c26e8035025a2acc1508efc80a3142c1a540378a5e006400480010022014485a839b006d014602880190012000400880a9216a13748f18ef510fe3bba028c52f003200e40008025172242d401b80010daa42d400c8009002202a482284fd00a221fc7f18f5f057a03a424981390719014600c800900223d7ca018fe301d20e7c15e832b1dc100de00085090032017c0048011012202a46688ccd1db203cc76b84dd096a13d40574019803200240088001006e42d46e540378022002400c8dcd006e0004054814f09621b541358295282e13f49018d7c806f00446e98001004a024405482f31b8e02ac03b8dca80330064028800100220244054803680a3000426f82772799006603a85fb001200040088091015200647ed807900a23b7c778803500c901462fd8fdb000201e4008809101520254055809d00a2427204ac011004a024476b901f006a1f6485d809917ea0674a2283fe80f33f6c2fd8011012201e419180ab0136025466985670ade15d484e8fe1210a0acc99480da812b004401285fb1fb601e4048832301563b7404d80010a12137c0468c7f012a0a2c035802d04e2186c30682290fe6231c63d40958cb202543e987cb1ffe403c8798684815700d417840798002004476f8ef119fe33ec77e80350302142413082750fa61f2c2b385690ad60b0c7ff88411ec63aec0b381c1036616ac78390230b761d7c7748189249e1a14175865b0cba0c9c1ea40758bf6002400080111fb63bac58b801100123bdc000809101523b645ce80351dea01967f080518ace02aa004c001216a002200ccb170001002694180090032000458b815f1bd5002600c800100a2019403a8009216a09747994009803201440328075032e00040088025012202a403b964f0fb242ec3fa809929f20a3400440778a120fd42b984d31fb613ec5d080f3061e16e203ac2c72291019602880650032000401280a91e6a01d491980791d8e0a3412b8f2280cb0004008809101520192028d28300a101967ed8b6e80a3006400090b51e11006680287cb1ec6014400c8011250600047b087d31ffe02a41e794fd00ee095c85280650da2497203bd28300a2006400890050f963d8c95182bd29fa3d841e785cf0fa63ffc00080a9204601dc032cdd909be3c542e780910d5e1b4427e814501961d7c789865900d6010c3424051a00a1f2c7b1800125461b5418d9044808717ec01bc0372189006680287cb1ec6006402180510ace0192055c6cb27fa13ec1f34065837a4c7c75d8ecd2c1e3d02028c043003240143e58f63032e000484e85fb037a3aec6bb8f41008b1b2c212404385222654148804305860afc00c8345200a1f4440087cf1f221f2c7b187d31082065c00080251af214b40de94fd263e06e476682570a123ca421e81f3029a20bc43280450ace04647d38f06808b082c2424043a00a1f2c7b192a2806f52ac1ef4019a00a1f2c7b1964e8003004400c88b300021f6485d80370302073201bd237000300640088045008600947be901f006e0144032829907da099c08e8109053600b412d801b00020132032c051008a0064170804311660044b27823319da041c13280d280a3011400c96530022059a022c011050a06f40088285200a1f2c7b1804302fa0244054801905c203e475d862d024d006602188b3002202a400c828502fa060c0fb8197200a1f2c3e78f63211a09dc0a780451d76082c4358869102623744628385043e1b4c1f14045803200440de82848033004400c8169008a004445981cd08de02a49628139042603a432c8f9a808b004418188b3039a010c083802501524c8c3e78f91029e12c413b86d30caa17ec245856700ca166200cc019008a010c0548d85015501160228019041201441d882b104d9014680287cb1ec6014400c40ab86d203b2028c639057a4a8a022c019116607ec459917f008a00ec95187d90fea53e4a228164808b22cc8bf80452292074a022c3ab008622cc0f48011012202a402884cf01c10066459801903f6011494181d2808b22cc80287cb1ec6010c0f48197002202440548051099e3d1c9518165057a03aa00cc1970086004404880a9200a1f3c91f804501e20064149811b029e082c435881304a64234022820b10d223741c2829504d62d8a00cc043200a1f3c91f804501e2001c84681970022009404880a9003217fc055814f023740c41d4862d022102ae240820b023e048c433814d2971006602190050f9e3e4472a923f008a082c433888d0fa63ffc078846f0faa10fc012848b0ad6046c145803b0cb21f2c7b180ab0ece006433f40ab811a198200cc6b90a5e4a8c15e80ab00320d4440a83f282371964342820b10ce1d0c7ac40f1a47e011401b90050f963d8c0218011012202a4107821d04324a8c26782bd263e) (ReplayFast.packedGroup 6 0xae0009425000b013402d80010a2e0144336806f005601dc1428659085e00ec04681a72b361124145800f006600143af812a80ef0004037802b292606f4037804d00b611bc000852d0cda00ec03b8c0b03ee00cc21e828f254a0af4ad18147189255e203bc03b000201bc026805b08de14b432c957900e6302c28b95a1025d01ce1d7804c80df013402d846f0002145c028852d00de01cc0be81070cb255e419f813a80e7016c014800100a200e403b8285029653f43ec87db0fba1fd43e1880129f201a40a3824b00e6069203bc077009a196405a805b0002145c028833f011b11bc296816700f303a41da919280ef013432c803900b600a423780010a5a02340a594fd0fb21f6c3ee88330f8620042cd8069049604a4039c1bd000206640f984350da63f4c155831e80df000428b8051009a02a407d806f252202840d7803b00e60f6ca478147075e03a2039c04d02fa041c1d780ec80df00c4000405b80b60144000804d24da060c0e68c6b03f60b1cb27814d0fbe059441085ab214204a202dc00100b649b460581e880b70084000851700a2016c8bc94fd09621f6481b87f529f20cfc0b2405ba4da0732028d15d000100760cf81be800b013403c900c80030074028800100b6068ca7580c500de00ec0e48001009a0b2432c866d015202fc07b870b0d7a001412080bb0b96453c03b87d90b8e0e640ec8a8680df0004056810a80b7000405682cb00de03142b9850f00b6000411d870b291e0902037c00104761c2c1208039009a0b2432c83c480a30134000801d05921964296823d00a208eca7c87f90fba53f41208fdb018a019e237957880a3000400e8051017e019c33583a72805019e000801d00a202fc14a91010b5601bc03980a9027208f405682cb012a19a48428a7306e6043c08a811307de076c13180c5030e03ac13f8067048102560548001003a02b416583bd0a6e02061b9885680df0074000823d0152014405f8139007606640de80ad0596013427b806f052a3f8ca019203235a0e9c040809515fe1fa4582813d15e200b40a58240812b16dc9818b5d0cf60f245ad83071699020658a9303169101be000801d09ee08f40548051017e04e401d8199037a02b4165878d00de1ae43d587a31f8616dc2d882951fc6480c1828f95150204cc53e406f800208f40548051017e04e401d8199037a14b4040806f016222fa040c4f7228901be2788001047a06f402682c90cb214b4358862700de1f64a7e80b304820c44089406f8f1a000428780c508de13dc0548051017e04e401d823d037a01341648659059614b404688330baa171c14a8fe32806440490183a700de16dc9818b5701c22d141e48307169501be57d8b310fd2102a028c0010b5608f402682c9058e1af4b2787df1042428401d81a900de52c200ec0a9003a593400890c5013a03ca00ed64d00221424000870b2716007471a8c7118ea368c0408e470ae653ac02885a509a6182c5d04081804200040268e4d18ea14b425a83311c364b8c5d8810b0ace1d7c71f8485051e2164428885b1ffe3d8c3e48f77012a4dac1748686803b0004b2680110e164e2c0268659003a312c7178d9708e20504716808125323842040c4b509ba008402686590a1214b42d581a325c62ec40e2810b0ace15bc2ba875f01021214096858710b22144595901d1ffe3d8c42e834328ba2aa45dd86a3079a40320a0c70b0002365c04d8c4b0a12507ca75860b1c2216940a0401d8e16013435e82c70cb200049c5852d09ba3ddca3187df0f1a208445e83490da2048c3138435003a194a0a6c1030d6d0506a47808080231b5c5778b170a12137468a90931f9600440a08ee70b2e15bc9f9401186ce0dac008414182c2498c1ac8d7c825b11bc296808d231612142e294a282530de401d41238da21eaa05dc04d0d7a54cc05d881a81471dfc4c9826c80fb0dbc1ae81610b5901460008e3f0796368a026c00100a201f415682ed0a2e00c40518213053e566c0aa8123009a1644107912f0439048e028807d00020ab414f80312b36055428b905903124672051c051000201f48ae82ac80fb0004054807d059602b428a86670542048c051812d02524352096d125278e10a415087030942184408d95b703fa09140d18309060e577a051d1250152028c2508d8503f9028e03e8001024602b416580a2825307b415086670f0a1dccb01870906e614da051d3c7224a10a48ed82a10a2a1dfc797847b0145048e1508515015a0b2c3c5823f0232028a07bc0f90e1603da03ed405006202a40918c0b00f9048ea0282b90062566c90c81ab1f261464054821101f5028e539855114e63f340514115821a160a028c0510062509428680a9022a0a7c61c959b0602046c26e811f189a410430d952d068605ec1ab82b52ac9047e26e921504de13f4a0b8645046208b431185b882371bf4334917c822b5014028c00100a242d472281151c662c247258d150daa2c4471380eb1b41045602880010a120454b2b8e4a822b014400090b51c8a0b84729849909ba407c3ed87c310c202746d08e9f187e4cda04ed0c50da2137401682710e4202746be811506d60d941dc8f2121c2095c1fd41198e061bc4308840881e3137436e40eb805212d48bc40e196a62d643508b5081a71b4432940af8296047a055c1b52cae37da04ec6d12cd9)))) (q (q (ReplayFast.packedGroup 6 0x1f2c7b0913c80f3063c0d08189032a01e401d40098122063c0b3818300120734024806103a6075c06cc535066d00260df81650306059c06c81c303ae19640d6803b0526065400487cb1ec2059c0b88e83001624340e9825524a106b60c181c303ae19640b380d9037e059403781e9003e14ac2d081ad01b6022c0498903232d070e8ca8166837f060c0b381bf038346540eb41bf8122059c03081cd113e059a023c04705160a4414681d701bf4ad401d4047808e075c03781e927961f4c41080df037e45fc17c41bf808e075c03781e901be185c9e587d310821ae463e833d00761d7cb2a83d481bf185c21e832f0075011e03781e927961f3c3e181df01220b8407e801f02ce052c06f930d03a600fc034824b037e0f941738046837f059c98681d30fa220043e5808b03e607e40c185c9201d037e15e81bf057a19b4170838b008f01bc0f4824d049e4f2c3e98821117a3ffc3e782f9087207940f3818300823dbc89487150bd6037c302804706a506fe541944c8003000418541bd8002326a0dcc0011b6506d60008db48363000413d41a9800208920d2c0011d25067e0008e8c8333000473d418b800239ba0c0c0011b5105de0008c8482cf00040e1415f800232220adc0011d2905660008e8682af000472c41538002396a0a8c0011cc505360008e56828700046d241418002397209ec00102ad04d60008c76825b0004703412b80023232094c0011b5d04860008da6822f00047324115800239a2089c0011c19043e0008d90821b000461b40fb8002398207bc0011c0903be0008e0a81d7000473e40e7800239c204fc001013d03860008e7e8177000473340898002022205ac0011d1d02ce0008dac8163000473a40af800239da055c0011cd502a60008e9a81430004643408780022fba041c001010d01ee000808280ef000403d4071800201c202ec00100b901ce0008c34809f0004027402f800200ba037c0a100e601dc01b806f0e1606c47ed80c52c1e1fc203bc06f031201dc05580a100760a3401280990fa220043e98821087a01cc01b80d50e1606c42d58fdb009602a43f881d7030631ac02090a10ebe0af42dc84e309e22f542cc40a9814201cc38580a900dd02ae0508073006e1c2c03781b10b563f6c05581cc8153583c0d840a180de01dc7ed80a900ea0282055d3fd0fe1028601b81a1031e009405587cb282202840eb40ab835205943859591039902a60398fdb018a01d603a803681430a946018667009600b41c38b79003651ec08c82b7021a080a03cc5150f160cbc5708d7f071101be01b807300de3f6c03c80c480df00dc03c806e810b449415081ed017a29fa037c07700de00ec146870b06063f6c0e68183087a009404c87d31ffe2084016808506720254541918903ad0256146823705fa0af41259125045e53bc0eb408580de00ec03b8fdb0e16073421e828d0606009404c87d31082576c1eb406f9fb600dc0378085031e07bc0b24085806e1fc4037878b07762b8417183ac80df01cc01b870b02c601bc04287f10a2a1e2c2e08ae115ba166c04a8b270f963d841b0913c812b1c2c11983ac811b403c0e940859fb6040c012870b0b66073203cd4c70fe101de01b80d51fb607ec3f880772c1e04ba03bc03701aa01dc7ed81fb0fe201cc38581630362531a03bc03701aa3f6c0fd8075a5861fc2039d46d006d01be03780db047901be06d818b047500de000803700ba01bc25e4037800200dc7ed81c2806f0004037802f0e160224039804f05224e943e7908d0fa63ffc04880f709c600b413886e90286065c01b80751ede027a03ac5fb0902406c117803b07460fe2039c001102e017404386671fb6032c0e1406f800201bc02781590002070c000806f009e09a4605805d0d92185c457814e80df01cc00080750fa601bc605809700b901d6039926100e901ce0008c0b00ba00b41348225010e0a2c149803b2b1e08a41c3950f21fa01cc1b882d1050209241ec8637207501ce0008c0b00ba00b4043829300760e1c112950f21fa006c5bc958f04d204c40868085222212c40394075800201d47ff8c0b00ba1a143af806f119a1ae403b8d170f5901de35c8fff04d20edc00082a900ea00b41348225010e563c114807716f20e1c168872721fa0dc400d810d163d01de134958f052a0b4c2fd82810d02108435c903a80eb000432c809e80e7053c0e1406f8002302c02e81970002441c0444067828e012409a4021804202ba02dc1e91d0a0592028c555005703bc015404d80021964807880908de3a22020c29100e900e63bf84fd09f64b84145811680570e94298809c800b12c43574001800200141d0800500025964000800520c2010400080e9005600e46e28073280a36ea01cc001000a5944026866d29fa1f7c41080391d8e5014163839c8073008401c814b29fa1f6c3e18069049645e4258800501d6013436880d315de189c0908ecc8057010400080052ca200ac2868ead1b7203acb2b8eae808300040029651005614b4026804120c201446ef8dd71b8e196403340518a5a0004002804120c20704b28804d00a21964163814d1b9611bca0280791b91014600080050b420104830850d0156374a020c1030b42070400080052ca22abc276948f0fc2062c02890c501ce0104a028ee0808301040264051a0c21434774967906f1) (q (ReplayFast.packedGroup 6 0x1a071c0e309ba01c2071c2e101c60234b1e84d50043008403f40e3902e0b84b05805481c301b41d58397054e0c02038c03700e102ceb2380b281bf591c0dc40d38ace012a067c027003e023205ec2912be24062052c111025e11c4abb406981f201a407a40a38146011c0da40a3801a06e2050c0070142050c29986ae8143137400340978a66037482340958a664192046c1e90a125a2405940858a162ea42aa800d01e501fe03f8107024214cc97b807880ff137408340799ba2041c6e980792c16048203cc0791166372a03cc107024203746e380d11b2a00d404586bd0a561964299846f004e124480c87cb0ebe20242cd80758a121abc258886c80c7018c071809b0b9e496c0af406380c605fc03a82e106be1c043cc806306aa048c0a280e511d501d61af87010f32018c3838363253a2bbc9cb813503ba161c050819315362fdc091407381e603c2037c08d030501b603686fd0dde1c0437f86f5001a0dfc299823f007501b6036803b0576037a036c00d01a22ac413e834e806314640068533068e03441538287069e05e4052400d8062027ca12800c80d3035401b4031854e016c333850d0d8e460a006c03124320ae4006405b80b6013c28c8069259e4b34001406980b6013c01b911880b7011c936851722b6000e0018088808f509432c965120b6069c0d580470162053408b846f2989011e82d81af0356069ca12850d00de11bc02380bb01d20a3c018808f0a56168478185fb053e0c0408f8c4c808f01bc237905b035e069c32c8047298a055a023c06d0d7a416c0d5805b051e052c023806880df416c0d781ab034e01b4b288153022a038421e866280db143482c942500b65014830850d034e01b4018808709ba0a7c180811b023e3134114861b068605ec1ac835705be5592036c05b008f00c414f804680d343143688af480bb418408a405bacb200da016d647006d008e02e801100ba016c011824b00e600b4034806d09ba431406983df0ede08342f9817a80db017428490c51f9613ec10a406980b600b4011805d049601cc08684dd0da2034c1ef804b0f5a1dbc2f98a7280b7016c02e402380ba008c087805b89c2006a011c05d09ba017485a80f70046017c284805b00d2044c079826b16121b540969417007e12d427e806d170e2664a2387c10f7e03bc42e8d0b0b8a4f8a034d0c500b9016e02e850900b6595c096405b80ba42d407b8023007e12d43eb805d009714248628fcb1dce081c231403d8d9e028c849402d96de017200dc6d100a1001e00d80070076077c7ed80750011006e01080710036001c01d80cf07650086076801b043a0084120829103be01c402a8009005a025c3e58f61000e00ec2b9959305f500b60ef80710036015400480070d4e00ea010c01b03be01c402a8009000e086c01d401b800e00ec00d832f05ca0bbc08c86212b65006e003803b065e159c01085730bf6001c01d81df001200b400d8240805b01c427e8ab1017a56a2010c00700760b941d6401b832e4272003c00700e2006c0768f25000e008400d80ed076601c2010c007003603b48ca80708037077c4598009000e01c41708055003613f4110401b800e01c40ef88b300120b8402a83ab03d90066aa98108800f462401b806f03be1fc42b98008800700240018019280a001c09e810300760ed401b807102960754a7c81b70fee3d8484687fd1a4e34d421e83c1005e0aac03c8af28033017401b819726461f2c7b080712c2a01dc2b3801b06e616ac0d480832b56006200dc13d020609e2001c03700e2027c00180071d0a04f2003c031006e566c93f9290800700dc038814b005206c403d846f00ba022c0cb9323213a48f43e987cf0faa17ec25888210f8642340108003000e041408083390e3a01a4201824b06ee08ac29588770b3e445c01b8071036201ec017824d05420a74027838b007617f49d790a08013006c062829f039a006c06281670a2e00c400485672b36597402d401b807a073400d8091030600242b3802d051a0a4401d81d7288a016a01ec01b03d2007c0e6819727961f3c3e1814b0012159c8468021000e01a41258003067253d40b280ff0fa220040488183031e06840b385ab1dca00ec01e83a7009600b417080fd14e6183411593cf00fd00b60168166809700ec0b381b302ea07cc042843d03ae01840fd403d82ce4f1c0c381d7036601840f9843d03f500b60fd80610381006e8c481cd032e059c06a81fb030600242b381d718d619641489133119a1f4c3e785fb1ffe2084846801b04be00ea00dc025032e059c06a81fb005a012c21e8095007a006a004c1cd02de04c400480c5007601bc0f4814b03f610f468895a302c905be00480c5035e4e62098c16700123c9406240938012031203cc031008f04c48038161072208a200bc66d0715002e7b085a102e2002c0b740098012005c1c5809302ca168406d800903f601bc0f481d7227e1f2c7b087d31ffe022c0b380470076040c0c1934f201e05bc0e94047801207ec02381cd00de07a489f87d31ffe01e48e74093812606240cb81cc8313059c0ce904d0075024e00481fb00de07a400b81d7227e1f4c7ff8047039a068c2de80798ebe4d3c0c14017801207ec03781e9003e01e40b2944500760a340ce80990fa621049e386c5002d01e62d0965500f201bc0f4801f0126) (ReplayFast.packedGroup 6 0x3aa008c00d0046000436380391681000e00180110001006e58480008007006c00080030a12004cb2b80050002077c0108b6f000200a402381a5007e12d496a87c10f7e13743fa8fdd10ba53e4a3080fb0c4e45bc2b384890bf61b4432540138026027400040138002142400987568037000c00d8001005e137c006807f004500be006800103be01ca00dc00d004600043678aef162200f4b0a800480070004001819f03be006c36384dd0022021200dc19f0002137c36580508007077c00084dd016a011c00180130aaa004407940138da20002001c01b0003027c02d80230026000404181a90ae615bc2ba816723ee032a000c0011b0a004a000c0130a2a000c038809f00b6008c01792e3000204f49e585a10f963d84b2a913c805f00bc001809f00b6008c146939b0075004e0018071013e016c011801f009e1964009816708de4124017803328220a4480c87cb0ebe05c409e81a30b7a01ec04f805b0046013c045801302ce11bc038801f0006412401794110f96198429586591012167414887d31ffe3dbc2fe81b10066406438a8891114a05c409e882100da1f3c7c888bd010606a42b3915500ee18bc2ba9129057a56ac19a8a728027013c01b803b0ae6027c02d80230526143c32c800300e2007c04192e3027a065413987d31ffe004a01bc0030a1e020c0d485b48007021c0178003007600dc09c813c806f058c0464003813e14ac02d8023006e04f42d081d500d202240db8907012a000c02740999e92463204ac08b0cb20bfa01bc089013e016c011819b00d201c400f852b0b56000c0278659052602643e5814b006e025409981372ad646b454d4095811623fc40480952ad629b48d685d914f502560d9813f04a2171453a4037811201c404f852b00b6008c00f80690336000c027865902960a4c04c87cb011600dc47f8809012a06cc0ed82510866171c53d4095811201c40a5809f00b601a401b8a6d0b9229da01bc087005e00dc0b0835708ca5562001c515221e000a043c087009e145404a85ab000615cc9fe40958112027c02d8023012a00ec146961d02790256043804f288a023604f805b011201c4011801f027a040c2d94087813e016c04480710046007c045852b00f606c435e865928220a4480c87d30f963ffc7a48f6f027a1c5404384f70a1e059c23785fd101219842ce889107061af4148801f28221f4c410806d0fa2200421e84590336428412782c5100a06ec0a481f2810f22cc001407f8a121b2c01c854c807b04ac01e407d8d9e2bba03cc659017901b6160824d05ed019668a8114806341840c54021813e0084011850d20b200140108023006203aca028159013e4184073843d034e198c0a84031a84a027a010c021000a03ac04f8031016a21fc584815a806342d404f40218042027c04882e116dd008604f8509004202a40188b77016900c601080a9000a2d9c0ad86cb096a01b2010c005227e1f3c7c8801f216a02d4368875702b6034c8aa400580ca00c401080e116de00c42848065000a4b8c0da802100ca008c0e581b901c2060414880a70fa63ffc3e581430b42022c01880050cb23dbc80780c10bf604a4237941b01190196a06803182fa03840e5807100aa02342878021048203b410e8291000e01e400b80050cb24b8c09d80c10322029c23887cb023a2d943af91cf001600ea002c0e301ca026c2b38573011a0014148936f01ca026c00282910ae6072c067850900ca11c401881b50cb21af4060814300fa0f4403c407d8062038401083f0806303942b980cf01360014258809500fe50443e58f61006253e40504031896202542848533077a15d42b7806300fa4212002c0e50ae602340e580cf0ace06e42998031000a1212018c1cb0ade15d40dc8533185a30a407285090136214442d8f610faa021c151908500620ef4b22859b1b86036cac6408781ca072c053907f2c9601e2032c0d1013603940e580651bea0a4408e81290a66159c002936e80cb038c0e5806500f21324298850901ca026c0e58095282e06e40da86b90cb20a44043808d019e11bc24890190f961d7c0b88bb10285021e072809b039602540dc8291036a196429894170d72021c89987d31ffe1a042fd80b880cb026c0728567039601946fe829124b212c425f80a280cb03940ef85310a12072c2ba856f00c6131c03e8065200a42143e583bd1ec23102032c1df00420384a8680f30832189c0728573011a11bc57786b9019e14ac04d808b0ace19641488261092201949b790190bfe1f4c3e587d1057a082c45e88090cc2200489888670d5a06cc44685c7048e1d9a072c02104821424b448022813703846ef852b0396377432c85670ae6023423780e500fe026ca6280a0813703840768509030214cc04d8c07086e0ef2072c46f004203846cb818101da592c04a8db9096254ec1bd40e381c2072c038805501a1038606681cb24b6001c824807881a315cc04640cd802201c2051d36f011901b6285877f030900c629983468043008405180d101c614cc0668ddd00da0eac3338397006216bc07040e381a2205c10e40d181a2039405140d1811a008406680a30cda38f4b0580ec819b3c9405140218146038c17080d1019a0082071c0e30147028c03840e381c6205c17080e9011a544c02a40e98a2e58f403f933d000d0396b1e807f2ca2))) (q (q (ReplayFast.packedGroup 5 0x406a80050036063400f926a80270004011801b0122018406a8005003e003400981552bd6009a009c0010046006406c80010046006c04880610042004c0c6802d00122c9c3e58f612c4605b2016c0010046006c04880610026006417080252c4d009e0c68098804b018c104401b80361b5400080970035008e00080dd0a66335427b800101ba14cc00682d51ee6031c029956d0511006e0008f250002361400d83f68043000400680668037000405680d680230d6c89a400d8002004444f800d00360024000857305c2082406a86030da6135c00c858f0b3204dc0b0835906ae0d3200dc0230ef61dbc11382e1001a0824010823d0466084c00d808107d900860008021044e0034011877b0ede0b8410480190102000400980610036049a011c6d3001a0b8410480190046000429a88f10c6601648054023801a16ac0128009044e008c11e821300360fb2012c5730a1e16e2011c001001a089c06a80050046585410c8061024d008e0008021844e00341fb401b8002035480880048033000400c80490469004e1fe800080233c94000400d8daa000406e84ab000203742998011001a000406e80630a660ccc26e834d04d6499a008c00100a6073c061400d8002037429982d903a2031a001c2910599000600190b50001000e008800100061b3c009801b007a003425a8b1100090036006814f0045006e03e80008007004c00880030002006c0118021008e43fc0c54021804243bc073401b80360094055887f019900960a784b1245e0002009c0110006019400040118022004c0cf800102be185c02240138022000c0098023022a02c4000802500be02ca012c0b50a561af432c8291004a022c0008509000a44fc80c87cb0ebe2ec40a985a12c9a0132009c05d000100460008011002606640138023008e03aa013c01301d600440098199005200040018117005e11bc2848659018205349718bb10ace1d7c016800520324dbc35c84b50eae02ba009c003002200bc0188033004e039c32c86bd012200040098005227e1f4c7ff80430d01009e0009647000a00840008509004e1af432c90190ebe2ec489f87cb011611bc29581711012166c03c84b5028214c403a4033805e062c01380010a1200cc81787cf1f223f2c02585310ace45540d2403381be0002018c00300220004011803100060004023803321de0082019c001008e039a017c001051600bc019802320c6244ca0280ba806700bc2378291054600d40de810b01f6036c2d080a926461f2c7b08171227a195c1b0402f851611bc0008177022e06648318029004601ac08580db029a46342d08f61227a0e54b22865702e2) (ReplayFast.packedGroup 4 0x840818037008e205c00d80db1ec2088c7414019803e00b40028037008e205c00d8011009a008401f808b006a00a4019846f0f961f3c42e8e830cc2014c7c8954128c2197c8aa84870af618ac38d85a28023007c0168103006e011c40b801b01b6004401e81b301924c8a008c01f006e011c40b801b01b64c8c01b8047102e006c00f802d00aa168400880190206036c28a8035006211bc01287cb1ec205c40b5865703660d1c2d485a70046009c0278059008605cc3188a73094901562d08037008e205c00d9225005d007e01b80470b56007c00c8374803f001401b8047102e006c0268021256e00bc00f8049008a068c8d683c3288a0c0c57c4037916600dc00bc5090027004c7e5400d808e075a005c00d002d0006005800080a70034052400f801a003a028c0b70001013e0ae8000809b0034092404ba3a60002024d2a90001011e000800d00a901165f28000808723c4000403da262000201cd33d000100de00681fa806b00340fb4033801a07d2018c00d03d500be0068168805b0034097402785b60002011c2dd000100860068110803f071c000401b801a02fa00cc5350001004e29980008023015c000400da0920004006801300460b8401282d5055e14d402b88f1108618cc008832d08562fea009c0230032003400981468033)) (q (ReplayFast.packedGroup 3 0x54410804b057a0be421a91ad0f4d004600085ab000e072c0098009001a007474e8bb1018a00ec3af8183033a0102001c5090a2e0312000c0030a12145c0004003802600248ad8001839600340c1865902ca1684047800b03ce07940028007018a44fc14880db018249bc00180410f9611d423987450e2a01bc0009344801f072c00b8046800b00142848010800b072c023800f000a4372008c011003200e2002c4d9000900662708004802300ac002400f86fa0022003c0170022017c003800e802300dc0238817003600a40188005003e00440268021256e00bc00c80a70516008c42884870bf60142011c02d0b42) (ReplayFast.packedGroup 1 0x1166003c00280070396000400884f10a12145c0018009001a024c89f8291008a012400585b10fa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok48325 : (runProg 6 (evenMask 217) (s48325,get4 s48325 0) p48325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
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
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h74 h82 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s48325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z808,Z4492,Z808,Z808⟩,⟨Z1547,Z5981,Z1547,Z1547⟩,⟨(R Z2562 u52 52),Z6886,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z189,Z3694,Z189,Z189⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4755 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1726,Z6112,Z1726,Z1726⟩,⟨(R Z2776 u38 38),Z7119,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z3976 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1233,Z5073,Z1233,Z1233⟩,⟨(R u101 Z1899 101),Z6449,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),Z7634,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4239,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5370 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2198 108),Z6619,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3550,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u82 Z924 82),(R Z4564 u112 112),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1580 91),Z5998,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2585 82),Z6936,(R u82 Z2585 82),(R u82 Z2585 82)⟩⟩,⟨⟨(R Z295 u69 69),Z3783,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4780 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1788,Z6234,Z1788,Z1788⟩,⟨Z2811,Z7297,Z2811,Z2811⟩⟩,⟨⟨(R u10 Z482 10),(R Z4028 u8 8),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1250,Z5138,Z1250,Z1250⟩,⟨(R u37 Z1961 37),Z6483,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2978 121),Z7694,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z700,Z4292,Z700,Z700⟩,⟨(R u85 Z1482 85),(R Z5470 u124 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6728,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3603,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z967 91),(R Z4652 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u64 64),Z6043,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2683 116),Z6992,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3829,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1155,(R Z4834 u8 8),Z1155,Z1155⟩,⟨(R u108 Z1846 108),Z6264,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2875,Z7353,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z558 91),(R Z4096 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 Z1351 82),Z5206,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6523,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u57 Z3106 57),(R Z7794 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u47 Z739 47),Z4352,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1511,(R Z5656 u112 112),Z1511,Z1511⟩,⟨(R u110 Z2380 110),Z6771,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3352⟩⟩,⟨⟨⟨Z150,Z3645,Z150,Z150⟩,⟨Z1021,(R Z4712 u124 124),Z1021,Z1021⟩,⟨(R u128 Z1648 128),Z6070,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 Z2714 37),Z7065,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z391,Z3866,Z391,Z391⟩,⟨Z1201,(R Z4882 u8 8),Z1201,Z1201⟩,⟨(R u116 Z1863 116),Z6312,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2924 57),Z7434,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4172,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1384 91),(R Z5320 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2106 121),Z6560,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3167⟩,⟨⟨Z778,Z4420,Z778,Z778⟩,⟨Z1531,Z5907,Z1531,Z1531⟩,⟨(R u47 Z2406 47),Z6829,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3483,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z815,Z4508,Z815,Z815⟩,⟨Z1551,Z5985,Z1551,Z1551⟩,⟨(R u116 Z2568 116),Z6893,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z193,Z3719,Z193,Z193⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4764 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1736,Z6130,Z1736,Z1736⟩,⟨Z2781,Z7128,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z424 1),(R Z3984 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1237,Z5078,Z1237,Z1237⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6453,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z2945 121),Z7643,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5381,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2251 108),(R Z6624 u119 119),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u110 Z3203 110)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3566,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u82 (R Z930 u81 81) 82),(R Z4580 u124 124),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u91 Z1590 91),Z6018,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2606,(R Z6944 u119 119),Z2606,Z2606⟩⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,⟨(R u82 Z1132 82),(R Z4785 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1813,Z6246,Z1813,Z1813⟩,⟨Z2821,(R Z7305 u119 119),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z522 27),(R Z4036 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1254,Z5144,Z1254,Z1254⟩,⟨(R u37 Z1971 37),(R Z6488 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2982 121),(R Z7703 u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4303 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1496,Z5487,Z1496,Z1496⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6736,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u81 81),(R Z4660 u112 112),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1632 u64 64),Z6055,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2692 116),Z7001,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z352 u69 69),Z3835,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1167,(R Z4849 u8 8),Z1167,Z1167⟩,⟨(R u116 Z1850 116),(R Z6286 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2898 116),Z7362,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z570,Z4127,Z570,Z570⟩,⟨(R u27 Z1364 27),Z5221,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2047,(R Z6528 u119 119),Z2047,Z2047⟩,(R u57 Z3117 57)⟩,⟨⟨Z753,Z4364,Z753,Z753⟩,⟨Z1515,Z5716,Z1515,Z1515⟩,⟨(R u47 Z2386 47),Z6782,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3658,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u82 Z1027 82),(R Z4728 u124 124),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u128 Z1652 128),Z6090,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7072,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z395,Z3875,Z395,Z395⟩,⟨Z1208,(R (R Z4888 u8 8) u112 112),Z1208,Z1208⟩,⟨(R u37 Z1880 37),Z6316,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2928 57),(R Z7442 u119 119),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z639,Z4184,Z639,Z639⟩,⟨(R u91 Z1389 91),Z5341,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u10 Z2126 10),Z6569,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z784,Z4436,Z784,Z784⟩,⟨Z1535,Z5955,Z1535,Z1535⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6837 u119 119),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z826 u112 112),Z4532,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u27 Z1559 27),Z5990,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2574 82),Z6920,(R u82 Z2574 82),(R u82 Z2574 82)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1111,(R Z4768 u8 8),Z1111,Z1111⟩,⟨Z1760,Z6137,Z1760,Z1760⟩,⟨Z2801,Z7137,Z2801,Z2801⟩⟩,⟨⟨(R Z455 u74 74),(R Z3995 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1242,Z5092,Z1242,Z1242⟩,⟨(R u101 Z1937 101),Z6458,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2949 57),Z7652,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4268,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1428 91),(R Z5416 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6713,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3226⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3574,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z934 u81 81) 82),Z4604,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1597 91),(R Z6022 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2623 116),Z6974,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3813,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1136,(R Z4802 u8 8),Z1136,Z1136⟩,⟨Z1818,Z6252,Z1818,Z1818⟩,⟨Z2829,Z7335,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z541 91),(R Z4048 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5165 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1985 101),Z6496,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7733,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4316,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1503,(R Z5503 u124 124),Z1503,Z1503⟩,⟨(R u110 Z2372 110),Z6740,(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1011 u18 18) u52 52),Z4676,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1640,Z6060,Z1640,Z1640⟩,⟨(R (R u116 Z2697 116) u124 124),(R Z7014 u119 119),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z383,Z3854,Z383,Z383⟩,⟨(R u85 Z1175 85),(R Z4857 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 Z1854 116),Z6303,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u128 (R u116 Z2902 116) 128),(R Z7375 u119 119),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z582,Z4140,Z582,Z582⟩,⟨(R u27 Z1374 27),(R Z5293 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2060,Z6536,Z2060,Z2060⟩,(R u121 Z3136 121)⟩,⟨⟨Z764,Z4380,Z764,Z764⟩,⟨Z1519,(R (R Z5771 u112 112) u124 124),Z1519,Z1519⟩,⟨(R u47 Z2391 47),Z6790,(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3376⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3665,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 (R u82 Z1031 82) 116),(R Z4740 u8 8),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6094 u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2757,(R Z7080 u119 119),Z2757,Z2757⟩⟩,⟨⟨Z399,Z3881,Z399,Z399⟩,⟨Z1216,Z4920,Z1216,Z1216⟩,⟨(R u101 Z1889 101),Z6320,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2932 121),(R Z7451 u119 119),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,Z4208,Z644,Z644⟩,⟨(R u91 Z1393 91),Z5351,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2148 110),Z6590,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u128 Z3188 128)⟩,⟨⟨Z796,Z4456,Z796,Z796⟩,⟨Z1539,Z5959,Z1539,Z1539⟩,⟨(R u57 Z2503 57),(R Z6846 u119 119),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4544 u124 124),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u27 Z1566 27),Z5994,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2581 116),Z6929,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1124 85),(R Z4774 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1765,Z6158,Z1765,Z1765⟩,⟨Z2805,(R Z7150 u119 119),Z2805,Z2805⟩⟩,⟨⟨(R u10 Z475 10),(R Z4008 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1246,Z5111,Z1246,Z1246⟩,⟨(R u101 Z1941 101),Z6463,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2953 57),(R Z7665 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z683 10),Z4273,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1470,(R Z5447 u112 112),Z1470,Z1470⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6720,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4628,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,Z6038,Z1614,Z1614⟩,⟨(R u116 Z2676 116),Z6983,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,⟨(R u82 Z1140 82),(R (R Z4823 u8 8) u124 124),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1831,Z6256,Z1831,Z1831⟩,⟨Z2859,Z7344,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z550 91),Z4077,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,(R Z5177 u112 112),Z1307,Z1307⟩,⟨Z2011,Z6503,Z2011,Z2011⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z7746 u119 119),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z729,Z4332,Z729,Z729⟩,⟨Z1507,(R Z5601 u112 112),Z1507,Z1507⟩,⟨(R (R u110 Z2376 110) u112 112),Z6767,(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1015 u18 18) u52 52),Z4696,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1644,Z6066,Z1644,Z1644⟩,⟨(R u37 Z2703 37),Z7057,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨Z1182,(R Z4866 u8 8),Z1182,Z1182⟩,⟨(R u108 Z1859 108),Z6308,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2915 57),Z7425,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z608,Z4156,Z608,Z608⟩,⟨(R u91 Z1380 91),(R Z5297 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2067 57),Z6540,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z774 u111 111),Z4404,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1527,(R Z5787 u124 124),Z1527,Z1527⟩,⟨(R u47 Z2398 47),Z6820,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3384⟩⟩,⟨⟨⟨Z184,Z3689,Z184,Z184⟩,⟨(R u116 Z1035 116),(R Z4747 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6108,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2766,Z7110,Z2766,Z2766⟩⟩,⟨⟨Z403,Z3934,Z403,Z403⟩,⟨(R Z1225 u8 8),Z5065,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1894 101),Z6340,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2937 121),Z7465,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z654,Z4224,Z654,Z654⟩,⟨(R u27 Z1398 27),Z5361,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2170,(R Z6595 u119 119),Z2170,Z2170⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z803 u8 8),Z4472,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1543,Z5969,Z1543,Z1543⟩,⟨(R Z2537 u81 81),Z6860,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,Z4496,Z809,Z809⟩,⟨Z1548,Z5982,Z1548,Z1548⟩,⟨(R (R Z2563 u18 18) u52 52),Z6889,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩⟩,⟨⟨Z190,Z3696,Z190,Z190⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4758 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1728,Z6122,Z1728,Z1728⟩,⟨(R Z2777 u38 38),Z7120,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z3979 u8 8),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1234,Z5075,Z1234,Z1234⟩,⟨(R u101 Z1901 101),Z6450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7635,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4240,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z5371,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2200 108),Z6620,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z926 82),Z4568,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u91 Z1584 91),Z5999,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2586 82),Z6937,(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1129 85),(R (R Z4781 u8 8) u124 124),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1791,Z6235,Z1791,Z1791⟩,⟨Z2813,Z7298,Z2813,Z2813⟩⟩,⟨⟨(R u10 Z484 10),(R Z4032 u8 8),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1251,Z5139,Z1251,Z1251⟩,⟨(R u37 Z1962 37),Z6484,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2979 121),(R Z7695 u119 119),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4296,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨Z1483,Z5472,Z1483,Z1483⟩,⟨(R u37 Z2294 37),(R Z6729 u119 119),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z971 91),(R Z4656 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1629 u64 64),Z6044,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2685 116),Z6993,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3830,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1156,(R Z4838 u8 8),Z1156,Z1156⟩,⟨(R u116 Z1847 116),Z6282,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7354,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,⟨(R Z1356 u74 74),Z5214,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6524,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z3111 57),(R Z7815 u119 119),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u47 Z742 47),Z4355,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1512,Z5659,Z1512,Z1512⟩,⟨(R (R u110 Z2381 110) u112 112),Z6776,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3353⟩⟩,⟨⟨⟨Z151,Z3651,Z151,Z151⟩,⟨(R u116 Z1022 116),Z4716,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1649,Z6071,Z1649,Z1649⟩,⟨(R u101 Z2732 101),(R Z7066 u119 119),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z392,Z3868,Z392,Z392⟩,⟨Z1202,(R (R Z4885 u8 8) u112 112),Z1202,Z1202⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6313,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2925 57),Z7435,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z618,Z4175,Z618,Z618⟩,⟨(R u91 Z1385 91),(R Z5324 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2109 121),(R Z6561 u119 119),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3176⟩,⟨⟨Z780,Z4424,Z780,Z780⟩,⟨Z1532,(R Z5946 u119 119),Z1532,Z1532⟩,⟨(R u47 Z2407 47),Z6830,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z817,Z4516,Z817,Z817⟩,⟨Z1552,Z5986,Z1552,Z1552⟩,⟨(R u116 Z2570 116),Z6898,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3724,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,(R (R Z4765 u8 8) u124 124),Z1095,Z1095⟩,⟨(R Z1737 u38 38),Z6132,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2786,Z7129,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z443 65),(R Z3988 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1238,Z5084,Z1238,Z1238⟩,⟨(R u101 Z1934 101),Z6454,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2946,Z7644,Z2946,Z2946⟩⟩,⟨⟨(R u10 Z672 10),Z4256,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1423 91),(R Z5401 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2253 108),(R Z6701 u119 119),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R Z931 u81 81) 82),Z4584,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u91 Z1591 91),Z6019,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z6971,Z2613,Z2613⟩⟩,⟨⟨Z317,Z3792,Z317,Z317⟩,⟨(R u82 Z1133 82),(R Z4788 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1814,Z6247,Z1814,Z1814⟩,⟨Z2824,Z7332,Z2824,Z2824⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4040 u8 8) u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5150 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6493,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7709,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4304 u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1500,(R Z5490 u112 112),Z1500,Z1500⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6737,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R (R Z4664 u112 112) u124 124),Z989,Z989⟩,⟨Z1634,Z6056,Z1634,Z1634⟩,⟨(R (R u116 Z2694 116) u124 124),Z7006,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z380,Z3837,Z380,Z380⟩,⟨Z1168,(R (R Z4852 u8 8) u112 112),Z1168,Z1168⟩,⟨Z1851,(R Z6288 u119 119),Z1851,Z1851⟩,⟨(R u128 Z2899 128),Z7367,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u10 Z576 10),Z4128,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1367 27),(R Z5261 u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2056,Z6533,Z2056,Z2056⟩,(R u57 Z3118 57)⟩,⟨⟨Z755,Z4368,Z755,Z755⟩,⟨Z1516,(R Z5736 u112 112),Z1516,Z1516⟩,⟨(R u47 Z2388 47),Z6783,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3372⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3660,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 (R u82 Z1028 82) 116),(R Z4733 u8 8),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨Z1653,Z6091,Z1653,Z1653⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7073,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z396,Z3876,Z396,Z396⟩,⟨Z1210,(R Z4890 u8 8),Z1210,Z1210⟩,⟨(R u37 Z1881 37),Z6317,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2929 57),Z7444,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,Z4192,Z640,Z640⟩,⟨(R u91 Z1390 91),(R Z5345 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u10 Z2137 10),Z6570,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z787,(R Z4444 u112 112),Z787,Z787⟩,⟨Z1536,Z5956,Z1536,Z1536⟩,⟨(R u57 Z2490 57),Z6839,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z827 u112 112),Z4536,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u27 Z1560 27),Z5991,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2578 116),Z6922,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3757,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1115,(R Z4769 u8 8),Z1115,Z1115⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨Z2802,Z7142,Z2802,Z2802⟩⟩,⟨⟨(R u10 Z463 10),(R Z3996 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1243,Z5098,Z1243,Z1243⟩,⟨(R u101 Z1938 101),Z6460,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2950 57),Z7657,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4269,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1446 u124 124),Z5417,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6715,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,(R u47 Z3231 47)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z4612 u124 124),Z936,Z936⟩,⟨(R u91 Z1598 91),(R Z6024 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),Z6979,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z326,Z3816,Z326,Z326⟩,⟨Z1137,(R Z4803 u8 8),Z1137,Z1137⟩,⟨Z1819,Z6253,Z1819,Z1819⟩,⟨Z2830,Z7340,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z544 91),Z4056,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5168,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z1988 101),Z6500,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7738,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨Z1504,Z5505,Z1504,Z1504⟩,⟨(R u110 Z2373 110),Z6745,(R u110 Z2373 110),(R u110 Z2373 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1012 u18 18) u52 52),Z4680,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u128 Z1641 128),Z6062,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z7034 u119 119),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z384,Z3858,Z384,Z384⟩,⟨(R u85 Z1176 85),(R (R Z4861 u8 8) u112 112),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z1855 108),Z6304,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u128 (R u116 Z2903 116) 128),(R Z7395 u119 119),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R Z590 u44 44),Z4144,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1377 27),(R Z5294 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2061 u112 112),Z6537,(R Z2061 u112 112),(R Z2061 u112 112)⟩,(R u121 Z3137 121)⟩,⟨⟨Z771,Z4384,Z771,Z771⟩,⟨Z1521,(R Z5773 u112 112),Z1521,Z1521⟩,⟨(R u47 Z2392 47),(R Z6791 u119 119),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3378⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3666,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1032,(R Z4741 u8 8),Z1032,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6095 u119 119),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2760,Z7107,Z2760,Z2760⟩⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,⟨Z1219,Z4922,Z1219,Z1219⟩,⟨(R u101 Z1890 101),Z6337,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2933 121),Z7453,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,Z4212,Z645,Z645⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6592,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,(R u110 Z3192 110)⟩,⟨⟨(R Z798 u8 8),(R Z4460 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5960,Z1540,Z1540⟩,⟨(R u121 Z2516 121),Z6848,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3545,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u82 Z920 82),Z4548,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1570 27),Z5995,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 (R u82 Z2582 82) 116),(R Z6930 u119 119),(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨Z285,Z3775,Z285,Z285⟩,⟨(R u85 Z1125 85),(R Z4776 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1773,Z6160,Z1773,Z1773⟩,⟨Z2807,(R Z7170 u119 119),Z2807,Z2807⟩⟩,⟨⟨(R u10 Z478 10),(R Z4009 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1247,(R Z5120 u112 112),Z1247,Z1247⟩,⟨Z1958,Z6464,Z1958,Z1958⟩,⟨(R u57 Z2954 57),(R Z7685 u119 119),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z685,Z4276,Z685,Z685⟩,⟨(R Z1473 u21 21),Z5454,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2276,Z6721,Z2276,Z2276⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z947 27),Z4632,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1617,Z6040,Z1617,Z1617⟩,⟨(R u116 Z2677 116),Z6984,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1141,(R Z4827 u8 8),Z1141,Z1141⟩,⟨(R (R Z1843 u44 44) u52 52),Z6258,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2862,Z7345,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z554 91),Z4079,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1329 u18 18),Z5189,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2028,Z6504,Z2028,Z2028⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7766 u119 119),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u47 Z731 47),Z4336,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1508,(R Z5610 u112 112),Z1508,Z1508⟩,⟨(R (R u110 Z2377 110) u112 112),Z6768,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1016 82),(R Z4700 u124 124),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u128 Z1645 128),Z6067,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u37 Z2706 37),Z7058,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z388,Z3862,Z388,Z388⟩,⟨(R u85 Z1186 85),(R Z4867 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u116 Z1860 116),Z6309,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2917 57),Z7426,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4160,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1381 91),Z5309,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u57 Z2070 57),Z6557,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z775 u111 111),Z4408,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1528,Z5788,Z1528,Z1528⟩,⟨(R u47 Z2401 47),Z6821,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3385⟩⟩,⟨⟨⟨Z185,Z3690,Z185,Z185⟩,⟨(R u85 Z1070 85),(R Z4750 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6109,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2768,Z7115,Z2768,Z2768⟩⟩,⟨⟨Z404,(R Z3946 u112 112),Z404,Z404⟩,⟨(R Z1226 u8 8),(R Z5066 u112 112),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1895 101),(R Z6341 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),(R Z7466 u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z656,(R Z4228 u112 112),Z656,Z656⟩,⟨(R u27 Z1399 27),Z5362,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2181 47),(R Z6596 u119 119),(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z804,Z4476,Z804,Z804⟩,⟨Z1544,Z5970,Z1544,Z1544⟩,⟨Z2541,(R Z6861 u119 119),Z2541,Z2541⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3477,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,Z4500,Z811,Z811⟩,⟨Z1549,Z5983,Z1549,Z1549⟩,⟨(R (R Z2565 u18 18) u52 52),Z6891,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨Z191,Z3708,Z191,Z191⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4759 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1734 u38 38),Z6124,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2778 u38 38),Z7125,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z3980 u8 8),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1235,Z5076,Z1235,Z1235⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6451,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2943 121),Z7640,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4244 u124 124),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z5372,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2205 108),(R Z6621 u119 119),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u110 Z3201 110)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3563,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u82 Z927 82),Z4572,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1585 91),Z6000,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2587 82),Z6938,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R Z297 u69 69),Z3786,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1130 85),(R Z4783 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1799,Z6236,Z1799,Z1799⟩,⟨Z2815,Z7299,Z2815,Z2815⟩⟩,⟨⟨(R u10 Z485 10),(R Z4033 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1252,(R Z5141 u112 112),Z1252,Z1252⟩,⟨(R u47 (R u37 Z1969 37) 47),(R Z6485 u119 119),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2980 121),Z7697,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z705,Z4300,Z705,Z705⟩,⟨(R u85 Z1487 85),Z5477,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2296 37),Z6732,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),(R Z4657 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1630 u64 64),Z6053,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2686 116),Z6998,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3831,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1157,(R (R Z4842 u8 8) u112 112),Z1157,Z1157⟩,⟨Z1848,Z6284,Z1848,Z1848⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7359,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u10 Z566 10),(R Z4112 u124 124),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u27 Z1362 27),(R Z5215 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6525 u119 119),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z751,Z4356,Z751,Z751⟩,⟨Z1513,Z5671,Z1513,Z1513⟩,⟨(R u47 Z2383 47),(R Z6777 u119 119),(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3355⟩⟩,⟨⟨⟨Z155,Z3652,Z155,Z155⟩,⟨(R u116 Z1025 116),Z4720,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1650 128),Z6072,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u101 Z2734 101),Z7070,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z393,Z3873,Z393,Z393⟩,⟨Z1205,(R (R (R Z4886 u8 8) u112 112) u124 124),Z1205,Z1205⟩,⟨(R u37 Z1878 37),Z6314,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2926 57),Z7436,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z621,Z4176,Z621,Z621⟩,⟨(R u91 Z1387 91),Z5325,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2112,(R Z6562 u119 119),Z2112,Z2112⟩,(R Z3180 u64 64)⟩,⟨⟨Z781,Z4428,Z781,Z781⟩,⟨Z1533,Z5953,Z1533,Z1533⟩,⟨(R u47 Z2408 47),Z6831,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3509,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z820,Z4520,Z820,Z820⟩,⟨(R u27 Z1554 27),Z5987,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R u82 Z2571 82) 116),(R Z6899 u119 119),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3750,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1109,(R Z4766 u8 8),Z1109,Z1109⟩,⟨Z1758,Z6134,Z1758,Z1758⟩,⟨Z2790,Z7134,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z447 65),(R Z3991 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1239,Z5086,Z1239,Z1239⟩,⟨(R u101 Z1935 101),Z6455,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2947 57),Z7649,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z673,Z4260,Z673,Z673⟩,⟨(R u91 Z1425 91),(R Z5412 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),(R Z6702 u119 119),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3570,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R Z932 u81 81) 82),Z4588,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u91 Z1592 91),Z6020,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2616 u52 52),Z6972,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3810,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u82 Z1134 82),(R Z4789 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1815,Z6248,Z1815,Z1815⟩,⟨Z2827,Z7333,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z531 27),(R Z4044 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5153,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6494,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7710 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u110 Z713 110),Z4308,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1501,(R (R Z5491 u112 112) u124 124),Z1501,Z1501⟩,⟨(R u101 Z2320 101),Z6738,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R Z4668 u112 112),Z995,Z995⟩,⟨Z1635,Z6057,Z1635,Z1635⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7007 u119 119),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z381,Z3839,Z381,Z381⟩,⟨(R Z1169 u21 21),(R Z4855 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6301,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u128 Z2900 128),(R Z7368 u119 119),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u10 Z577 10),Z4136,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u27 Z1368 27),Z5267,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2058 u112 112),Z6534,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u57 Z3123 57)⟩,⟨⟨Z758,Z4372,Z758,Z758⟩,⟨Z1517,Z5748,Z1517,Z1517⟩,⟨(R u47 Z2389 47),Z6784,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3373⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3661,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1029 82),(R Z4734 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1659,Z6092,Z1659,Z1659⟩,⟨Z2753,Z7074,Z2753,Z2753⟩⟩,⟨⟨Z397,Z3879,Z397,Z397⟩,⟨Z1212,(R (R Z4898 u8 8) u124 124),Z1212,Z1212⟩,⟨(R u37 Z1885 37),Z6318,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z7445,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z642,Z4200,Z642,Z642⟩,⟨(R u91 Z1391 91),(R Z5349 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6571,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R u128 Z3186 128)⟩,⟨⟨Z790,Z4448,Z790,Z790⟩,⟨Z1537,Z5957,Z1537,Z1537⟩,⟨(R u57 Z2493 57),Z6840,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z828 u112 112),Z4539,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u27 Z1564 27),Z5992,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2579 116),Z6923,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3760,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4771 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨Z1762,Z6139,Z1762,Z1762⟩,⟨Z2803,(R Z7143 u119 119),Z2803,Z2803⟩⟩,⟨⟨(R u10 Z471 10),(R Z4000 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1244,Z5101,Z1244,Z1244⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6461,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u57 Z2951 57),(R Z7658 u119 119),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,Z4271,Z679,Z679⟩,⟨Z1447,(R Z5436 u112 112),Z1447,Z1447⟩,⟨(R (R u108 Z2273 108) u124 124),Z6716,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3577,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z938 27),Z4616,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1606,Z6030,Z1606,Z1606⟩,⟨(R Z2646 u119 119),(R Z6980 u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨(R u82 Z1138 82),(R Z4809 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨Z2831,(R Z7341 u119 119),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z546 91),Z4064,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5171,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1997 101),Z6501,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7739 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z726,Z4324,Z726,Z726⟩,⟨Z1505,Z5550,Z1505,Z1505⟩,⟨(R u110 Z2374 110),(R Z6746 u119 119),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4684 u124 124),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u128 Z1642 128),Z6064,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7053,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z385,Z3859,Z385,Z385⟩,⟨(R u85 Z1177 85),(R Z4864 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 Z1856 116),Z6305,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2904 116),Z7423,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z598 108),Z4148,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1378 91),(R (R Z5295 u112 112) u124 124),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2062 u112 112),Z6538,(R Z2062 u112 112),(R Z2062 u112 112)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z772 u111 111),Z4388,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1524,Z5778,Z1524,Z1524⟩,⟨(R u47 Z2394 47),Z6818,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3380⟩⟩,⟨⟨⟨Z172,Z3668,Z172,Z172⟩,⟨(R u116 Z1033 116),(R Z4743 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6096 u119 119),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2762,Z7108,Z2762,Z2762⟩⟩,⟨⟨Z401,Z3884,Z401,Z401⟩,⟨Z1223,Z4962,Z1223,Z1223⟩,⟨(R u101 Z1891 101),Z6338,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2935 121),Z7458,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z647,Z4216,Z647,Z647⟩,⟨(R u27 Z1395 27),(R Z5356 u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z6593 u119 119),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3193⟩,⟨⟨(R Z799 u8 8),Z4464,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5966,Z1541,Z1541⟩,⟨(R u121 Z2519 121),Z6853,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨Z35,Z3546,Z35,Z35⟩,⟨(R u82 Z921 82),Z4556,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u27 Z1571 27),Z5996,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 (R u82 Z2583 82) 116),Z6934,(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩⟩,⟨⟨Z287,Z3776,Z287,Z287⟩,⟨(R u85 (R u82 Z1126 82) 85),(R (R Z4777 u8 8) u112 112),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1786,(R Z6162 u119 119),Z1786,Z1786⟩,⟨Z2808,Z7295,Z2808,Z2808⟩⟩,⟨⟨(R u10 Z480 10),(R Z4020 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1248,(R Z5131 u112 112),Z1248,Z1248⟩,⟨(R u37 Z1959 37),Z6481,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2955 57),Z7688,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z688 10),Z4280,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u85 Z1475 85),(R Z5457 u112 112),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6722,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z951 27),Z4636,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1620,Z6041,Z1620,Z1620⟩,⟨(R u116 Z2679 116),Z6989,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z336,Z3824,Z336,Z336⟩,⟨Z1148,(R Z4828 u8 8),Z1148,Z1148⟩,⟨(R (R Z1844 u44 44) u52 52),Z6260,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2863,Z7350,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z555 91),Z4080,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1344 82),Z5196,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2032 u38 38),Z6521,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7773,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u47 Z733 47),(R Z4344 u112 112),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1509,Z5616,Z1509,Z1509⟩,⟨(R (R u110 Z2378 110) u112 112),Z6769,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3341⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨(R u82 Z1018 82),Z4704,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1646,Z6068,Z1646,Z1646⟩,⟨(R u37 Z2708 37),Z7059,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z389,Z3863,Z389,Z389⟩,⟨(R u85 Z1188 85),(R (R Z4876 u8 8) u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6310,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2918 57),Z7431,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4164 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1382 91),Z5312,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2093 121),Z6558,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3155⟩,⟨⟨(R Z776 u111 111),(R Z4412 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1529,(R Z5848 u112 112),Z1529,Z1529⟩,⟨(R u47 Z2403 47),Z6826,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3386⟩⟩,⟨⟨⟨Z186,Z3691,Z186,Z186⟩,⟨(R u85 Z1077 85),(R Z4751 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6110,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,(R Z7116 u119 119),Z2771,Z2771⟩⟩,⟨⟨Z405,(R Z3962 u124 124),Z405,Z405⟩,⟨(R Z1227 u8 8),Z5069,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1896 101),(R Z6342 u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),(R Z7486 u119 119),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z660,Z4232,Z660,Z660⟩,⟨(R u27 Z1400 27),Z5363,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2188 47),Z6617,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u128 Z3197 128)⟩,⟨⟨Z805,Z4480,Z805,Z805⟩,⟨Z1545,Z5971,Z1545,Z1545⟩,⟨Z2547,(R Z6881 u119 119),Z2547,Z2547⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3479,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,(R Z4504 u124 124),Z814,Z814⟩,⟨Z1550,Z5984,Z1550,Z1550⟩,⟨(R (R Z2567 u18 18) u52 52),Z6892,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R (R Z4761 u8 8) u112 112),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R Z1735 u38 38),Z6126,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2779 u38 38),(R Z7126 u119 119),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z417 1),(R Z3983 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1236,Z5077,Z1236,Z1236⟩,⟨(R u101 Z1932 101),Z6452,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2944 121),(R Z7641 u119 119),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4248,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),(R Z5375 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2222 u111 111),(R Z6622 u119 119),(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z929 82),Z4576,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u91 Z1586 91),Z6017,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z6943,Z2594,Z2594⟩⟩,⟨⟨(R Z298 u69 69),Z3787,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1131 85),(R Z4784 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1812,Z6245,Z1812,Z1812⟩,⟨Z2819,Z7304,Z2819,Z2819⟩⟩,⟨⟨(R u27 Z518 27),(R Z4035 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,Z5142,Z1253,Z1253⟩,⟨(R u37 Z1970 37),(R Z6486 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2981 121),Z7702,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4301 u124 124),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u85 Z1493 85),(R Z5481 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6733,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),(R Z4659 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1631 u64 64),Z6054,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2689 116),(R Z6999 u119 119),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3833,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1158,(R Z4845 u8 8),Z1158,Z1158⟩,⟨(R u108 Z1849 108),(R Z6285 u119 119),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2897 116),(R Z7360 u119 119),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u10 Z567 10),Z4116,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1363 27),Z5218,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2044,(R Z6526 u119 119),Z2044,Z2044⟩,(R u57 Z3116 57)⟩,⟨⟨Z752,(R Z4360 u124 124),Z752,Z752⟩,⟨Z1514,(R Z5691 u112 112),Z1514,Z1514⟩,⟨(R u47 Z2385 47),Z6781,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3653,Z161,Z161⟩,⟨(R u82 Z1026 82),(R Z4724 u124 124),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u128 Z1651 128),Z6089,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7071,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z394,Z3874,Z394,Z394⟩,⟨Z1206,(R (R Z4887 u8 8) u112 112),Z1206,Z1206⟩,⟨(R u37 Z1879 37),Z6315,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2927 57),Z7441,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z630,(R Z4180 u124 124),Z630,Z630⟩,⟨(R u91 Z1388 91),Z5340,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2117,(R Z6564 u119 119),Z2117,Z2117⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z783,Z4432,Z783,Z783⟩,⟨Z1534,Z5954,Z1534,Z1534⟩,⟨(R u47 Z2444 47),Z6836,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u112 112),(R Z4528 u112 112),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u27 Z1558 27),Z5989,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z6917,Z2573,Z2573⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3752,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1110,(R Z4767 u8 8),Z1110,Z1110⟩,⟨Z1759,Z6136,Z1759,Z1759⟩,⟨Z2800,(R Z7135 u119 119),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),(R Z3992 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1241,Z5088,Z1241,Z1241⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6456,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u57 Z2948 57),(R Z7650 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z674,Z4264,Z674,Z674⟩,⟨(R u91 Z1426 91),(R Z5415 u124 124),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R Z6704 u119 119),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,(R u47 Z3225 47)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z4596 u112 112),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1596 91),(R Z6021 u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2618 u52 52),Z6973,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3811,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1135,(R Z4795 u8 8),Z1135,Z1135⟩,⟨Z1817,Z6250,Z1817,Z1817⟩,⟨Z2828,Z7334,Z2828,Z2828⟩⟩,⟨⟨Z534,(R Z4045 u8 8),Z534,Z534⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5156,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z1974 37),Z6495,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7730 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u110 Z717 110),Z4312,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1502,(R Z5493 u112 112),Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z6739,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R Z4672 u112 112),Z1006,Z1006⟩,⟨(R u128 Z1636 128),Z6058,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2696 116),Z7013,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z382,Z3841,Z382,Z382⟩,⟨(R Z1170 u21 21),(R (R Z4856 u8 8) u124 124),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1853 108),Z6302,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2901,Z7374,Z2901,Z2901⟩⟩,⟨⟨(R u10 Z579 10),Z4139,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u27 Z1371 27),Z5276,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2059 u112 112),Z6535,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,Z4376,Z761,Z761⟩,⟨Z1518,Z5760,Z1518,Z1518⟩,⟨(R u47 Z2390 47),Z6785,(R u47 Z2390 47),(R u47 Z2390 47)⟩,Z3375⟩⟩,⟨⟨⟨Z165,Z3663,Z165,Z165⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z4736 u8 8),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6093 u119 119),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2754,Z7079,Z2754,Z2754⟩⟩,⟨⟨Z398,Z3880,Z398,Z398⟩,⟨Z1214,(R Z4899 u8 8),Z1214,Z1214⟩,⟨(R (R u37 Z1888 37) u38 38),Z6319,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2931 121),Z7450,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z643,Z4204,Z643,Z643⟩,⟨(R u91 Z1392 91),Z5350,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6572,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨Z793,Z4452,Z793,Z793⟩,⟨Z1538,Z5958,Z1538,Z1538⟩,⟨(R u57 Z2497 57),Z6845,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u112 112),Z4540,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u27 Z1565 27),Z5993,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R u82 Z2580 82) 116),Z6924,(R u116 (R u82 Z2580 82) 116),(R u116 (R u82 Z2580 82) 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3762,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),(R Z4773 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1763,Z6140,Z1763,Z1763⟩,⟨Z2804,Z7149,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z472 10),(R Z4004 u8 8),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1245,Z5105,Z1245,Z1245⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6462,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u57 Z2952 57),Z7664,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4272,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1469 u21 21),Z5444,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6719,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨(R u27 Z941 27),(R Z4624 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1608,Z6032,Z1608,Z1608⟩,⟨(R u116 Z2674 116),Z6982,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z332,Z3818,Z332,Z332⟩,⟨(R u82 Z1139 82),(R Z4822 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1825,Z6255,Z1825,Z1825⟩,⟨Z2832,Z7343,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5174 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2009 u111 111) u119 119),Z6502,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7745,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u47 Z728 47),Z4328,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1506,(R Z5591 u112 112),Z1506,Z1506⟩,⟨(R u110 Z2375 110),Z6764,(R u110 Z2375 110),(R u110 Z2375 110)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1014 u52 52),Z4688,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1643,Z6065,Z1643,Z1643⟩,⟨Z2700,Z7056,Z2700,Z2700⟩⟩,⟨⟨Z386,Z3860,Z386,Z386⟩,⟨Z1180,(R (R Z4865 u8 8) u124 124),Z1180,Z1180⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6307,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u128 Z2905 128),Z7424,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u108 Z600 108),Z4152,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),(R Z5296 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2063 u112 112),Z6539,(R Z2063 u112 112),(R Z2063 u112 112)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z773 u111 111),(R Z4396 u112 112),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1526,Z5784,Z1526,Z1526⟩,⟨(R u47 Z2395 47),Z6819,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3382⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,⟨(R u116 Z1034 116),(R (R Z4744 u8 8) u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6106,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2764,Z7109,Z2764,Z2764⟩⟩,⟨⟨Z402,Z3886,Z402,Z402⟩,⟨(R Z1224 u8 8),Z5020,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1892 101),Z6339,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2936 121),(R Z7459 u119 119),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z650,Z4220,Z650,Z650⟩,⟨(R u27 Z1396 27),(R Z5360 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2160 110),(R Z6594 u119 119),(R u110 Z2160 110),(R u110 Z2160 110)⟩,(R u110 Z3194 110)⟩,⟨⟨(R Z801 u8 8),Z4468,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5968,Z1542,Z1542⟩,⟨(R u121 Z2525 121),(R Z6854 u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3547,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z922 82),Z4560,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1572 27),Z5997,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2584,Z6935,Z2584,Z2584⟩⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R Z4778 u8 8),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1787,Z6233,Z1787,Z1787⟩,⟨Z2810,Z7296,Z2810,Z2810⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4024 u8 8) u112 112),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1249,(R Z5135 u124 124),Z1249,Z1249⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6482,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2977 121),Z7689,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z699,(R Z4288 u112 112),Z699,Z699⟩,⟨(R u85 Z1481 85),Z5469,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6723,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3599,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4648,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1623,Z6042,Z1623,Z1623⟩,⟨(R u116 Z2680 116),(R Z6990 u119 119),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z343,Z3825,Z343,Z343⟩,⟨Z1154,(R (R Z4831 u8 8) u112 112),Z1154,Z1154⟩,⟨Z1845,Z6262,Z1845,Z1845⟩,⟨Z2869,(R Z7351 u119 119),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z557 91),Z4084,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 Z1348 82),(R Z5205 u124 124),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6522,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z3105,(R Z7774 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u47 Z734 47),Z4348,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1510,(R Z5636 u112 112),Z1510,Z1510⟩,⟨(R (R u110 Z2379 110) u112 112),Z6770,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R u116 (R u82 Z1019 82) 116),Z4708,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨(R u128 Z1647 128),Z6069,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 Z2712 37),Z7060,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨(R Z1199 u119 119),(R Z4879 u8 8),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u108 Z1862 108),Z6311,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2923 57),(R Z7432 u119 119),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4168,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1383 91),Z5313,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2100 121),Z6559,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3158⟩,⟨⟨Z777,Z4416,Z777,Z777⟩,⟨Z1530,Z5891,Z1530,Z1530⟩,⟨(R u47 Z2404 47),(R Z6827 u119 119),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3388⟩⟩,⟨⟨⟨Z188,Z3692,Z188,Z188⟩,⟨(R u85 Z1083 85),(R Z4753 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1712,Z6111,Z1712,Z1712⟩,⟨(R Z2774 u38 38),Z7118,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z406,(R Z3975 u8 8),Z406,Z406⟩,⟨Z1230,Z5072,Z1230,Z1230⟩,⟨(R u101 Z1898 101),(R Z6343 u119 119),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z7633,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4236,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5366 u112 112),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2194 u44 44),Z6618,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z806,(R Z4488 u112 112),Z806,Z806⟩,⟨Z1546,Z5972,Z1546,Z1546⟩,⟨Z2558,Z6885,Z2558,Z2558⟩,Z3470⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p48325 ok48325)
