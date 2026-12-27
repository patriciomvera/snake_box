import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s33577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297595049787416) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 8264979100320919928860) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698602707) (lf 990900777659367494) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 7305793462074738245692) (lf 8121131093) (lf 8121131093))) (node (node (lf 1188972293469052934) (lf 107215270019136) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 16443220149) (lf 864793394579767354) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057749) (lf 8781532959386884407304) (lf 68725987057749) (lf 68725987057749)) (lf 16980549821)) (node (node (lf 14429642899) (lf 963886881576763476) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767516) (lf 806221308240166920) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 59930162520133) (lf 8781650055176219508748) (lf 59930162520133) (lf 59930162520133)) (lf 3178785)) (node (node (lf 999886538786652302) (lf 1116987275789402136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026930679425286276) (lf 846754799298174990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943843) (lf 8191201130125690634266) (lf 16040943843) (lf 16040943843)) (lf 3342681))) (node (node (node (lf 1204359) (lf 878300893853155356) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 9150611967044938924060) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054867) (lf 8117197971152999383048) (lf 6376054867) (lf 6376054867)) (node (lf 16443547829) (lf 8707755023276515573828) (lf 16443547829) (lf 16443547829))) (node (node (lf 147336437276676) (lf 109964250431534) (lf 147336437276676) (lf 147336437276676)) (node (lf 1368215) (lf 13423181936) (lf 1368215) (lf 1368215)) (node (lf 1008927827197329564) (lf 7305550241306580729868) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17114718399)) (node (node (lf 10404224882845128286226) (lf 1026943873429831776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905906333) (lf 882780298319126536) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 999877188910317582) (lf 15906676933) (lf 15906676933)) (lf 3260715)) (node (node (lf 10625756967207516225564) (lf 9150593950447406153752) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1646791) (lf 1071955127940530202) (lf 1646791) (lf 1646791)) (node (lf 138554371817644) (lf 8781650062872800903194) (lf 138554371817644) (lf 138554371817644)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 109961767116830) (lf 4630814725) (lf 4630814725)) (node (lf 7449468943) (lf 7084387480700872769566) (lf 7449468943) (lf 7449468943)) (node (lf 8120885273) (lf 6936669400828223897608) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 8781713150650979549278) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171593) (lf 107214464221236) (lf 1171593) (lf 1171593)) (node (lf 16711622837) (lf 8265006131814288850990) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 882782497342226444) (lf 123710025195679) (lf 123710025195679)) (lf 139654889996480)) (node (node (lf 51129237069837) (lf 1135033563021803622) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114341567) (lf 639588116323221516) (lf 17114341567) (lf 17114341567)) (node (lf 16040911015) (lf 7305793436785970806798) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 756690506821730332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695883) (lf 135804450734112) (lf 1695883) (lf 1695883)) (node (lf 131407411994799) (lf 990899676335603744) (lf 131407411994799) (lf 131407411994799)) (lf 3342703))) (node (node (node (lf 4764852231) (lf 109964250382376) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 7822284270745919422504) (lf 434227) (lf 434227)) (node (lf 8255168603) (lf 7231862342004387381256) (lf 8255168603) (lf 8255168603)) (lf 68727732019261)) (node (node (lf 14295441541) (lf 1026927930309902400) (lf 14295441541) (lf 14295441541)) (node (lf 1126004373065261234) (lf 1008923977697722454) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510338081) (lf 8191201122429109239820) (lf 6510338081) (lf 6510338081)) (lf 3195149)) (node (node (lf 990895282651873420) (lf 774706007527112728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 990868890009886732) (lf 1597507) (lf 1597507)) (node (lf 136354878750888) (lf 846761396367786010) (lf 136354878750888) (lf 136354878750888)) (lf 3162439)) (node (node (lf 8412526040113757855876) (lf 7822203199355556839452) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1958095) (lf 990895278289027123) (lf 1958095) (lf 1958095)) (node (lf 2007267) (lf 8117414159328276348964) (lf 2007267) (lf 2007267)) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 963877532842246168) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 900825489059872796) (lf 12416524453) (lf 12416524453)) (node (lf 6241820755) (lf 1112518865097424988) (lf 6241820755) (lf 6241820755)) (node (lf 8389566517) (lf 8781532987974186729532) (lf 8389566517) (lf 8389566517))) (node (node (lf 11342651529) (lf 123156846174304) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123072213014) (lf 102266125025338) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861148) (lf 8781541966586139164680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 139104664527069)) (node (node (lf 7895918115861830975622) (lf 1026937276360065108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187757) (lf 1112467182413004808) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918501) (lf 6936669404126758780942) (lf 64328745918501) (lf 64328745918501)) (lf 3293473)) (node (node (lf 18144022470681) (lf 8264979098121896673304) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027664488512300269574) (lf 990869991333789710) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 8117450182627737239578) (lf 68727060930667) (lf 68727060930667)) (lf 3244381))) (node (node (node (lf 1335435) (lf 109964250284060) (lf 1335435) (lf 1335435)) (node (lf 129753983254668) (lf 1134992876326748188) (lf 129753983254668) (lf 129753983254668)) (node (lf 118211661586583) (lf 5682236760618164142088) (lf 118211661586583) (lf 118211661586583)) (node (lf 974951) (lf 8781641078763290329156) (lf 974951) (lf 974951))) (node (node (lf 1215997190170861574) (lf 95665028358190) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362543157) (lf 1026938374328189014) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 8781289767206029213708) (lf 1826911) (lf 1826911)) (lf 17114833145)) (node (node (lf 102815008792731) (lf 1135030264486920288) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298010295745849426076) (lf 1112497968739041288) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15369543845) (lf 7231862345302922264590) (lf 15369543845) (lf 15369543845)) (lf 3211569)) (node (node (lf 303139) (lf 6641539521041959993372) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 103358119960608) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 891802890870751264) (lf 62129856929895) (lf 62129856929895)) (lf 3424615))) (node (node (node (lf 1155205) (lf 1026907585788018718) (lf 1155205) (lf 1155205)) (node (lf 130854635823270) (lf 963880282023968798) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967193) (lf 8191047997842755108872) (lf 8120967193) (lf 8120967193)) (lf 8255135803)) (node (node (lf 1237139) (lf 109964250529850) (lf 1237139) (lf 1237139)) (node (lf 12416524441) (lf 8265096203806836424750) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 1062926485121400844) (lf 122610245099679) (lf 122610245099679)) (lf 3195139)) (node (node (lf 51131384602653) (lf 139651063988336) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819226783) (lf 806229005090111500) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8781532962685419290638) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277117)) (node (node (lf 99517413499043) (lf 810742501396086812) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 135805658841120) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983758) (lf 990900775847247904) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1026913083346157608) (lf 11208302727) (lf 11208302727)) (node (lf 1482931) (lf 8265096200508301541416) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 8707601867903835865096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14020088513050675347548)) (node (node (lf 810733705035399300) (lf 1144021520621748288) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1548349) (lf 123158725001312) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 8117450174931155845132) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 52229017165847) (lf 8486258962213521129496) (lf 52229017165847) (lf 52229017165847)) (node (lf 1614019) (lf 1112511163147206668) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 999883785980084250) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 15503532199) (lf 8486285986010308657180) (lf 15503532199) (lf 15503532199)) (node (lf 13893165199) (lf 891820483057057843) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 8117450188125295378468) (lf 2023651) (lf 2023651)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 1035935126880305176) (lf 548899) (lf 548899)) (node (lf 7181131823) (lf 963880281889751068) (lf 7181131823) (lf 7181131823)) (node (lf 7852433477) (lf 1071978769118249054) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 8781541995173441486908) (lf 16980582645) (lf 16980582645))) (node (node (lf 7379454317793297612932) (lf 126456924831846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515671) (lf 963875884916981824) (lf 1515671) (lf 1515671)) (node (lf 139103322218715) (lf 8707863076682223829000) (lf 139103322218715) (lf 139103322218715)) (lf 9335178535360133824700)) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 2214797321) (lf 2214797321)) (node (lf 139100906021037) (lf 74770213502984) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604253569890156580) (lf 8191048001141289992206) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227941)) (node (node (lf 53328528793625) (lf 963880281621315608) (lf 53328528793625) (lf 53328528793625)) (node (lf 127008023044231) (lf 1071955127135223822) (lf 127008023044231) (lf 127008023044231)) (node (lf 1639378441399517284) (lf 8117459189826991996954) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3162463))) (node (node (node (lf 1597603) (lf 1026906486276390940) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 783720903766032414) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 7231763262812585050120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 8191345269503022563398) (lf 2023655) (lf 2023655))) (node (node (lf 9961593105864873598982) (lf 878304193998700596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543145) (lf 123156845953120) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 7231817308207136849932) (lf 69825364451359) (lf 69825364451359)) (lf 17114800321)) (node (node (lf 8043618172539944263818) (lf 125357412712548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 1112510063367127048) (lf 4362592303) (lf 4362592303)) (node (lf 134705543946405) (lf 8707601871202370748430) (lf 134705543946405) (lf 134705543946405)) (lf 3375413)) (node (node (lf 15235063971) (lf 8264852999531353325596) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 107764152565792) (lf 876623) (lf 876623)) (node (lf 69826572574767) (lf 1071946878649925664) (lf 69826572574767) (lf 69826572574767)) (lf 3244397))) (node (node (node (lf 1613957) (lf 107212987826206) (lf 1613957) (lf 1613957)) (node (lf 4362461225) (lf 783720904437121064) (lf 4362461225) (lf 4362461225)) (node (lf 1549304248956272664) (lf 846751500763136008) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 16980598971)) (node (node (lf 10537345171) (lf 107214866874426) (lf 10537345171) (lf 10537345171)) (node (lf 4228358203) (lf 864790092018352180) (lf 4228358203) (lf 4228358203)) (node (lf 8265145767599913156766) (lf 7305649320498383061004) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3383707)) (node (node (lf 14832345243) (lf 6198808653873847435288) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 806234502648332300) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 8781541969884674048014) (lf 16711999689) (lf 16711999689)) (lf 3375425)) (node (node (lf 99517413499013) (lf 954857689472204828) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989319) (lf 891811143516471332) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712428351662) (lf 999920069864292384) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473779))) (node (node (node (lf 13355835527) (lf 1116999921246863400) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 954858790057574446) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 8117414143935113560072) (lf 14832853147) (lf 14832853147)) (lf 14020088509751603462204)) (node (node (lf 954862087519223940) (lf 117661167542358) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 33539064504349) (lf 8412724220483030745172) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504023779) (lf 8117459182130410602508) (lf 15504023779) (lf 15504023779)) (lf 3260687)) (node (node (lf 87421577519247) (lf 810742501127651352) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1112519959240359948) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 7305649328194964455450) (lf 893035) (lf 893035)) (lf 3260747)) (node (node (lf 15503581351) (lf 9371729701549977747484) (lf 15503581351) (lf 15503581351)) (node (lf 1695945) (lf 1112510067393658948) (lf 1695945) (lf 1695945)) (node (lf 2056403) (lf 8191246171619522560036) (lf 2056403) (lf 2056403)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 878294296783290396) (lf 1204357) (lf 1204357)) (node (lf 163834346553378) (lf 8412670146501176623132) (lf 163834346553378) (lf 163834346553378)) (node (lf 16443482325) (lf 6051162634893771505672) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 8707863105269526151228) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 136352529481848) (lf 1155085) (lf 1155085)) (node (lf 1466519) (lf 1135012670757371968) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 639588115048153100) (lf 123709890928797) (lf 123709890928797)) (lf 14093884496544902398014)) (node (node (lf 32437673631771) (lf 1117010368419266646) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557073053) (lf 738665109102297096) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681093) (lf 846754799298019342) (lf 130307497681093) (lf 130307497681093)) (lf 3457321)) (node (node (lf 53330676293661) (lf 8265096191712208519192) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 738675004706947098) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 8191345245313766752282) (lf 139104127639725) (lf 139104127639725)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 2483101701) (lf 2483101701)) (node (lf 909359) (lf 94568604106782) (lf 909359) (lf 909359)) (node (lf 8120885333) (lf 8707502788712033533960) (lf 8120885333) (lf 8120885333)) (node (lf 2040053) (lf 8781650087062056714310) (lf 2040053) (lf 2040053))) (node (node (lf 13892837519) (lf 1008913530995081268) (lf 13892837519) (lf 13892837519)) (node (lf 8120639513) (lf 8264952088618760306734) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 8707556834106585333772) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980385985)) (node (node (lf 18143888236557) (lf 1144039659006836836) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341855) (lf 1062947927477813256) (lf 8523341855) (lf 8523341855)) (node (lf 13208400238163494748198) (lf 8117414147233648443406) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359031)) (node (node (lf 55528894308389) (lf 774711505353768988) (lf 55528894308389) (lf 55528894308389)) (node (lf 1486246157188972610) (lf 135802974158880) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 110620845065368920025317422) (lf 999902477677985824) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162479))) (node (node (node (lf 1543577607) (lf 107213927809064) (lf 1543577607) (lf 1543577607)) (node (lf 167130062766120) (lf 1116987276863143976) (lf 167130062766120) (lf 167130062766120)) (node (lf 6241869907) (lf 999873890375434248) (lf 6241869907) (lf 6241869907)) (lf 16846250171)) (node (node (lf 10537345157) (lf 954870336271843392) (lf 10537345157) (lf 10537345157)) (node (lf 94905178124558541550665754) (lf 954868681635692608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371950412022486253726) (lf 8781388846397831544844) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260681)) (node (node (lf 12684861581) (lf 7084252369413516525592) (lf 12684861581) (lf 12684861581)) (node (lf 11806208975238779568160) (lf 1112496869495832588) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16711983273) (lf 8707863079980758712334) (lf 16711983273) (lf 16711983273)) (lf 3227973)) (node (node (lf 8412526040113757855906) (lf 1116987276057837596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989263) (lf 1062947929356861476) (lf 6375989263) (lf 6375989263)) (node (lf 1007715) (lf 1071978764487606304) (lf 1007715) (lf 1007715)) (lf 3375481))) (node (node (node (lf 1122313) (lf 107214062059566) (lf 1122313) (lf 1122313)) (node (lf 12685090997) (lf 837768498280611892) (lf 12685090997) (lf 12685090997)) (node (lf 14698569883) (lf 7305793433487435923464) (lf 14698569883) (lf 14698569883)) (lf 139105067180253)) (node (node (lf 10671562903) (lf 13423370352) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 9150593984532266614870) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504007331) (lf 8191345237617185357836) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 122608365592731) (lf 954857689203769368) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940565910645915652) (lf 135799215751182) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007723) (lf 8781388854094412939290) (lf 1007723) (lf 1007723)) (lf 3178841)) (node (node (lf 2751782921) (lf 9297969746852769595420) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 1112518863486812228) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 8781641061171104284708) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 878307490654584856) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 837755300114546716) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 1112510067527876678) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8117450201319434911804) (lf 8121131061) (lf 8121131061))) (node (node (lf 1188972293469052932) (lf 13423370412) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 16443154597) (lf 109963646435386) (lf 16443154597) (lf 16443154597)) (node (lf 68725718556701) (lf 8117459179931387346952) (lf 68725718556701) (lf 68725718556701)) (lf 16980484317)) (node (node (lf 10671546503) (lf 1008922874092453972) (lf 10671546503) (lf 10671546503)) (node (lf 11658900734477227950108) (lf 630578722608611336) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 59930162520101) (lf 8781713105571002810380) (lf 59930162520101) (lf 59930162520101)) (lf 3211553)) (node (node (lf 999903581552459926) (lf 1135001674298916888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276495052932) (lf 882803942785318926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846282987) (lf 8707709964190497603610) (lf 16846282987) (lf 16846282987)) (lf 3490139))) (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 9298185919634883772444) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 8190984947447971807240) (lf 6376054855) (lf 6376054855)) (node (lf 16443416757) (lf 8781541999571487998020) (lf 16443416757) (lf 16443416757))) (node (node (lf 11611119757) (lf 1008913530592428078) (lf 11611119757) (lf 11611119757)) (node (lf 2023591) (lf 1008922876307046484) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520860) (lf 8117206980551277395980) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17114587327)) (node (node (lf 10404368998033204142098) (lf 1035951072684589152) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401697964) (lf 882803942382665736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676901) (lf 1062927584633028622) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 10625756967207516225560) (lf 6198817663272125448220) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13490512009) (lf 90163376324640) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598572) (lf 8781713113267584204826) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457381))) (node (node (node (lf 1122437) (lf 109964250300446) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 8264979101420431556638) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 7231817306008113594376) (lf 8120967253) (lf 8120967253)) (lf 8523833451)) (node (node (lf 1155209) (lf 1116999922052169780) (lf 1155209) (lf 1155209)) (node (lf 12953526441) (lf 954873083842953262) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 891789696731185164) (lf 123710025162911) (lf 123710025162911)) (lf 139654621561024)) (node (node (lf 51131384569883) (lf 1144040762276560998) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325103) (lf 806222408020246540) (lf 12819325103) (lf 12819325103)) (node (lf 15503777959) (lf 8117450176030667472910) (lf 15503777959) (lf 15503777959)) (lf 3522875)) (node (node (lf 10773348927599102173188) (lf 9297915703657241051164) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794243) (lf 122057803939872) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 999906875724562464) (lf 140203773485231) (lf 140203773485231)) (lf 3408241))) (node (node (node (lf 4764917767) (lf 954870334661230632) (lf 4764917767) (lf 4764917767)) (node (lf 483379) (lf 963880282695057448) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 7305649318299359805448) (lf 6376087579) (lf 6376087579)) (lf 68727329366109)) (node (node (lf 14295670937) (lf 1035935129564659776) (lf 14295670937) (lf 14295670937)) (node (lf 9224227824150620029082) (lf 1026938376207237206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321697) (lf 8707709956493916209164) (lf 6510321697) (lf 6510321697)) (lf 3244301)) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 990890333708189708) (lf 565315) (lf 565315)) (node (lf 126459139653800) (lf 882790193923620890) (lf 126459139653800) (lf 126459139653800)) (lf 3211591)) (node (node (lf 6912548903) (lf 7895990175650529263644) (lf 6912548903) (lf 6912548903)) (node (lf 1695887) (lf 990895284127760444) (lf 1695887) (lf 1695887)) (node (lf 2007251) (lf 8191201135623248773156) (lf 2007251) (lf 2007251)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 1008913529116033048) (lf 548871) (lf 548871)) (node (lf 11342749833) (lf 8265006121918684200988) (lf 11342749833) (lf 11342749833)) (node (lf 5704933445) (lf 1071977669606621276) (lf 5704933445) (lf 5704933445)) (node (lf 7852564565) (lf 8117459208518689669180) (lf 7852564565) (lf 7852564565))) (node (node (lf 13490135177) (lf 123158389948512) (lf 13490135177) (lf 13490135177)) (node (lf 1515699) (lf 1116994973712973882) (lf 1515699) (lf 1515699)) (node (lf 12839492372788973043740) (lf 8191345235418162102280) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527037)) (node (node (lf 1253401) (lf 116561319690324) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 693629112828510216) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162274341) (lf 7231817309306648477710) (lf 59930162274341) (lf 59930162274341)) (lf 3326241)) (node (node (lf 35736342749213) (lf 900825488791437336) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106338197510) (lf 1112510063769780238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 8191237158922709663770) (lf 68727060930661) (lf 68727060930661)) (lf 3277149))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 129754989961356) (lf 1144000075715706908) (lf 129754989961356) (lf 129754989961356)) (node (lf 122609976533143) (lf 639585916024897544) (lf 122609976533143) (lf 122609976533143)) (node (lf 974935) (lf 8707863109667572662340) (lf 974935) (lf 974935))) (node (node (lf 1216014782356905990) (lf 107214061568046) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639465) (lf 117659287814230) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 693631310576697356) (lf 69825498701911) (lf 69825498701911)) (lf 17114833121)) (node (node (lf 120407194837147) (lf 1144037463741677664) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298023808193998979228) (lf 990866690986631176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079493) (lf 7305649321597894688782) (lf 134706081079493) (lf 134706081079493)) (lf 3244337)) (node (node (lf 319523) (lf 6862900449926877265948) (lf 319523) (lf 319523)) (node (lf 13490495625) (lf 103366105989152) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574827) (lf 990882084149297184) (lf 69826572574827) (lf 69826572574827)) (lf 3457383))) (node (node (node (lf 11074117765) (lf 1026927928028200990) (lf 11074117765) (lf 11074117765)) (node (lf 130853629116558) (lf 1008916278297755678) (lf 130853629116558) (lf 130853629116558)) (node (lf 1549304248956272724) (lf 8707556831907562078216) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 17114833147)) (node (node (lf 1269907) (lf 1026922978950807610) (lf 1269907) (lf 1269907)) (node (lf 16711622825) (lf 1008901981559586862) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 1071933684510359564) (lf 140202699612319) (lf 140202699612319)) (lf 3252619)) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 1112473779751305228) (lf 17114325167) (lf 17114325167)) (node (lf 16711999717) (lf 8117459183229922230286) (lf 16711999717) (lf 16711999717)) (lf 3309885)) (node (node (lf 125905692565667) (lf 837764099160358940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1925259) (lf 846775147242684452) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983726) (lf 999907975236206624) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359091))) (node (node (node (lf 13355786375) (lf 1026927928699289640) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 837765199745728558) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 8781388844198808289288) (lf 14967087323) (lf 14967087323)) (lf 14020088513050675347516)) (node (node (lf 954848893111255172) (lf 116561655455828) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 35738222026805) (lf 136352864600176) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843421) (lf 8191237151226128269324) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 52229017165839) (lf 756688307798474776) (lf 52229017165839) (lf 52229017165839)) (node (lf 1630403) (lf 1062947927746248716) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 1062934181702795290) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 11745419427) (lf 783712104586002460) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 891820490371940420) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 8191237164420267802660) (lf 2023635) (lf 2023635)) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 107212585173016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 163831125229602) (lf 1026930676673052700) (lf 163831125229602) (lf 163831125229602)) (node (lf 14832804051) (lf 5239505895649074839560) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 8191345264005464424508) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155211) (lf 11543863408) (lf 1155211) (lf 1155211)) (node (lf 2023609) (lf 1008911881190768704) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 8781650052977196253192) (lf 139103053766869) (lf 139103053766869)) (lf 2089087)) (node (node (lf 10268893321) (lf 1026938375871692886) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138605) (lf 98415417753608) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 8707556835206096961550) (lf 15906676963) (lf 15906676963)) (lf 3309861)) (node (node (lf 53330676293663) (lf 109961364242456) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489772093634) (lf 1112519959374577678) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441600868452) (lf 8191246166121964421146) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211615))) (node (node (node (lf 7158066364012550996100) (lf 1026927927893983260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 385063) (lf 864785697058848798) (lf 385063) (lf 385063)) (node (lf 1108007568553853078) (lf 7305550239107557474312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023639) (lf 8707854103567829532742) (lf 2023639) (lf 2023639))) (node (node (lf 10671480967) (lf 878307492533633076) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 1117015864433901664) (lf 4362543129) (lf 4362543129)) (node (lf 52232641437727) (lf 7305604284502109274124) (lf 52232641437727) (lf 52232641437727)) (lf 17114603713)) (node (node (lf 8043618171440365453450) (lf 1117018065000661092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 999873890375589896) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 8781388847497343172622) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 15235080355) (lf 711654510547943452) (lf 15235080355) (lf 15235080355)) (node (lf 745539) (lf 107760126033952) (lf 745539) (lf 745539)) (node (lf 69826438291503) (lf 882808885621522464) (lf 69826438291503) (lf 69826438291503)) (lf 3260781))) (node (node (node (lf 13221798021) (lf 1135014319085289502) (lf 13221798021) (lf 13221798021)) (node (lf 7583686697) (lf 810742502201393192) (lf 7583686697) (lf 7583686697)) (node (lf 1549304248956256280) (lf 882780298318970888) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 17114816747)) (node (node (lf 12147957907) (lf 1116999922454822970) (lf 12147957907) (lf 12147957907)) (node (lf 4094124059) (lf 963880283500363828) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194654) (lf 8117306059743079727116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178761)) (node (node (lf 103914386186381) (lf 774704908015468568) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592289) (lf 1112479277309526028) (lf 4362592289) (lf 4362592289)) (node (lf 16711999657) (lf 8191345238716696985614) (lf 16711999657) (lf 16711999657)) (lf 3547567)) (node (node (lf 125906229502117) (lf 963864888726962204) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731143) (lf 990882084149420068) (lf 7449731143) (lf 7449731143)) (node (lf 7584211053) (lf 1062970465587003424) (lf 7584211053) (lf 7584211053)) (lf 3506547))) (node (node (node (lf 13355901063) (lf 1135014319756378152) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 1008901985586118702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 8191201120230085984264) (lf 14967070931) (lf 14967070931)) (lf 16980599021)) (node (node (lf 954862087519273092) (lf 125357748936804) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 68723570860085) (lf 1008922872280514644) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 8191246158425383026700) (lf 15772459235) (lf 15772459235)) (lf 3293455)) (node (node (lf 122606218076311) (lf 837764098891923480) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459221260487139394) (lf 78068748386318) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8255299691) (lf 8117306067439661121562) (lf 8255299691) (lf 8255299691)) (lf 3293515)) (node (node (lf 15503515783) (lf 6862999529118679597084) (lf 15503515783) (lf 15503515783)) (node (lf 1843407) (lf 999906881429028932) (lf 1843407) (lf 1843407)) (node (lf 2056371) (lf 8707755005684329529380) (lf 2056371) (lf 2056371)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 94568469520412) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370914) (lf 9298113862040845713436) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16443416773) (lf 6936606350433440595976) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 8781650081564498575420) (lf 16980549845) (lf 16980549845))) (node (node (lf 147336437276676) (lf 138551552737404) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564839) (lf 1144019870012129344) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 6051171644292049518604) (lf 139103322218653) (lf 139103322218653)) (lf 17114816751)) (node (node (lf 50031738724379) (lf 1135024766928781398) (lf 50031738724379) (lf 50031738724379)) (node (lf 139101174472877) (lf 738665113665699848) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681061) (lf 882783596853854222) (lf 130307497681061) (lf 130307497681061)) (lf 3162411)) (node (node (lf 53330676293657) (lf 9150539907251877609496) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512069) (lf 882803943590625306) (lf 13490512069) (lf 13490512069)) (node (lf 139104127590573) (lf 8707854079378573721626) (lf 139104127590573) (lf 139104127590573)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 756691608145297438) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1144008873956327454) (lf 7449468967) (lf 7449468967)) (node (lf 5839167513) (lf 8781289765007005958152) (lf 5839167513) (lf 5839167513)) (node (lf 2039993) (lf 8707863122861712195676) (lf 2039993) (lf 2039993))) (node (node (lf 7600842271574514024582) (lf 1026919680415924276) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526453) (lf 8264979110216524578862) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8781343810401557757964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16711950529)) (node (node (lf 33537319477275) (lf 1144039662764933220) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953575611) (lf 1112518859460280328) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 8191201123528620867598) (lf 16040911075) (lf 16040911075)) (lf 3408183)) (node (node (lf 10773132748219717271556) (lf 6420223628153316507676) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1695939) (lf 120952453488672) (lf 1695939) (lf 1695939)) (node (lf 110621361578709332567638062) (lf 1062952873400696864) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3211631))) (node (node (node (lf 2617319431) (lf 878300894658461736) (lf 2617319431) (lf 2617319431)) (node (lf 167133283991592) (lf 900815594260381736) (lf 167133283991592) (lf 167133283991592)) (node (lf 8255152219) (lf 1062924286098145288) (lf 8255152219) (lf 8255152219)) (lf 16846119099)) (node (node (lf 12147990681) (lf 963877535526600768) (lf 12147990681) (lf 12147990681)) (node (lf 105016045559963) (lf 1008911877164236864) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 7231970430594467725324) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 14832345229) (lf 900805697581842456) (lf 14832345229) (lf 14832345229)) (node (lf 12953575613) (lf 891789696731340812) (lf 12953575613) (lf 12953575613)) (node (lf 15369576617) (lf 8781650056275731136526) (lf 15369576617) (lf 15369576617)) (lf 3260741)) (node (node (lf 8412490009117514285188) (lf 1135001674567352348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731087) (lf 1071946878650048548) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 1071986461069115424) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408249))) (node (node (node (lf 9740061028098481635332) (lf 107214464712756) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12416622757) (lf 864790096044884020) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 8117450172732132589576) (lf 16846119067) (lf 16846119067)) (lf 139105067180221)) (node (node (lf 10268893319) (lf 136352865214584) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 9298167937122211463254) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 8707854071681992327180) (lf 15772442787) (lf 15772442787)) (lf 3277083)) (node (node (lf 122606218043535) (lf 963864888458526744) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377215173) (lf 738668407637180430) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040960235) (lf 7231970438291049119770) (lf 16040960235) (lf 16040960235)) (lf 3211609)) (node (node (lf 2751766537) (lf 7084387479601361141788) (lf 2751766537) (lf 2751766537)) (node (lf 102157552558725185994768402) (lf 1071964475467087940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 8707863092075386617892) (lf 2007157) (lf 2007157)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 109964250251288) (lf 286725) (lf 286725)) (node (lf 11342766217) (lf 9150422815860589019164) (lf 11342766217) (lf 11342766217)) (node (lf 8043744303020015894674) (lf 1112519963132674118) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 8191237177614407335996) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268778631) (lf 116559776407636) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424759972) (lf 954865387127341114) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 8191246156226359771144) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980484285)) (node (node (lf 14429708439) (lf 1008922877850550356) (lf 14429708439) (lf 14429708439)) (node (lf 11658900736126696718364) (lf 1112466082901360648) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 55531981545509) (lf 693632410088325134) (lf 55531981545509) (lf 55531981545509)) (lf 3244321)) (node (node (lf 999903581552459918) (lf 900815593186639896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 990869989521514510) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946594) (lf 8781496940485470027802) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178845))) (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 103365704188044) (lf 9371972895929856196636) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976631495) (lf 8707493781512778776584) (lf 122609976631495) (lf 122609976631495)) (node (lf 991351) (lf 8191345268403510935620) (lf 991351) (lf 991351))) (node (node (lf 774704907278172292) (lf 1026916381881040942) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023575) (lf 1117009267364134996) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 8190993956846249820172) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 140203773386943)) (node (node (lf 10404369013426501156891) (lf 123158389456992) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9298023808194401697948) (lf 882780301741817864) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547845) (lf 1071934784021987342) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 10625756967207516209176) (lf 774706007795548188) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13490512009) (lf 98417296834592) (lf 13490512009) (lf 13490512009)) (node (lf 138554371768492) (lf 846766893925957664) (lf 138554371768492) (lf 138554371768492)) (lf 3359079))) (node (node (node (lf 11074084997) (lf 963877533244899358) (lf 11074084997) (lf 11074084997)) (node (lf 131404458745999) (lf 900825489194090526) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256153) (lf 7305604282303086018568) (lf 6510256153) (lf 6510256153)) (lf 8523833435)) (node (node (lf 9530605704) (lf 1135014320561684532) (lf 9530605704) (lf 9530605704)) (node (lf 12953526425) (lf 1008916279371497518) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 990868890009731084) (lf 123710025097375) (lf 123710025097375)) (lf 138555109933248)) (node (node (lf 33537319477261) (lf 136352529055856) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325087) (lf 639588120886624268) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 8191237152325639897102) (lf 131407143526599) (lf 131407143526599)) (lf 3178813)) (node (node (lf 95119098552483) (lf 9371702679952213475356) (lf 95119098552483) (lf 95119098552483)) (node (lf 1925315) (lf 135804584968224) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 1062957271447273504) (lf 140203773452463) (lf 140203773452463)) (lf 3441009))) (node (node (node (lf 4765048839) (lf 963877533915988008) (lf 4765048839) (lf 4765048839)) (node (lf 417827) (lf 1008916278968844328) (lf 417827) (lf 417827)) (node (lf 6107586587) (lf 8117306057544056471560) (lf 6107586587) (lf 6107586587)) (lf 68727329366077)) (node (node (lf 14295474309) (lf 107215269527616) (lf 14295474309) (lf 14295474309)) (node (lf 1126003273486450842) (lf 117661166862422) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321437) (lf 8781496932788888633356) (lf 15101321437) (lf 15101321437)) (lf 3260685)) (node (node (lf 18144022454287) (lf 8264852997332330070040) (lf 18144022454287) (lf 18144022454287)) (node (lf 581699) (lf 990868891822161932) (lf 581699) (lf 581699)) (node (lf 136354878521512) (lf 891797393312579610) (lf 136354878521512) (lf 136354878521512)) (lf 3227975)) (node (node (lf 6912598055) (lf 8264925057125391384604) (lf 6912598055) (lf 6912598055)) (node (lf 14966972615) (lf 1062952878165819452) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 8707709969688055742500) (lf 2007219) (lf 2007219)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 1026904287253135384) (lf 286739) (lf 286739)) (node (lf 12416524425) (lf 864776897878818844) (lf 12416524425) (lf 12416524425)) (node (lf 6241820741) (lf 1112519964609069148) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 8191246184813662093372) (lf 7852564533) (lf 7852564533))) (node (node (lf 13490266249) (lf 125355869429860) (lf 13490266249) (lf 13490266249)) (node (lf 1564857) (lf 1135009372222488634) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 8707854069482969071624) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 139104664395965)) (node (node (lf 18143619768329) (lf 1117009268907638868) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399665325) (lf 806229004821676040) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426180) (lf 7305604285601620901902) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178789)) (node (node (lf 53328528793629) (lf 8265006119719660945432) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736550504384708614) (lf 1062947927880466446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639371844329750628) (lf 8707745992987516633114) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293533))) (node (node (node (lf 1335443) (lf 1008892087766876188) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 9298275991627431346204) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951430) (lf 6051171642093026263048) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2040055) (lf 8781650085962545086532) (lf 2040055) (lf 2040055))) (node (node (lf 1216014783430647814) (lf 1116999921649516590) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3825639449) (lf 1135024765385277526) (lf 3825639449) (lf 3825639449)) (node (lf 53332690001951) (lf 6051225687487578062860) (lf 53332690001951) (lf 53332690001951)) (lf 17114833089)) (node (node (lf 6862900449933387776138) (lf 1035953271707844708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 990890333439754248) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 8117306060842591354894) (lf 134706081079461) (lf 134706081079461)) (lf 3309873)) (node (node (lf 811043) (lf 7084261378811794538524) (lf 811043) (lf 811043)) (node (lf 1646729) (lf 103362079457312) (lf 1646729) (lf 1646729)) (node (lf 69826572574823) (lf 999889283538255904) (lf 69826572574823) (lf 69826572574823)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1035935127282958366) (lf 13221601413) (lf 13221601413)) (node (lf 130854635823246) (lf 8265105202209998159902) (lf 130854635823246) (lf 130854635823246)) (node (lf 1549291054145634328) (lf 8781343808202534502408) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980599019)) (node (node (lf 1728659) (lf 1026927929907249210) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 9298167915131978907694) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 6936714439023520940044) (lf 140202699579551) (lf 140202699579551)) (lf 3318163)) (node (node (lf 10537361549) (lf 1144052856904466556) (lf 10537361549) (lf 10537361549)) (node (lf 17114325151) (lf 98415686189068) (lf 17114325151) (lf 17114325151)) (node (lf 15504023753) (lf 8191246159524894654478) (lf 15504023753) (lf 15504023753)) (lf 3326269)) (node (node (lf 125906229436579) (lf 864785696924631068) (lf 125906229436579) (lf 125906229436579)) (node (lf 1053962173398139018) (lf 882803944261713956) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1076488969238724782) (lf 1062958370958917664) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3391859))) (node (node (node (lf 10134610055) (lf 1035935127954047016) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 864786797510000686) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 7231970428395444469768) (lf 14832853203) (lf 14832853203)) (lf 14020088513050675216444)) (node (node (lf 954862087519273106) (lf 116561655914580) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 35738222026781) (lf 8265105231896812109908) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8707745985290935238668) (lf 6913040483) (lf 6913040483)) (lf 3211535)) (node (node (lf 52231030448159) (lf 9371702677753190219800) (lf 52231030448159) (lf 52231030448159)) (node (lf 1728707) (lf 1112518859728715788) (lf 1728707) (lf 1728707)) (node (lf 7315742819) (lf 1071941381091754010) (lf 7315742819) (lf 7315742819)) (lf 3195211)) (node (node (lf 15503515811) (lf 9150368772665060474908) (lf 15503515811) (lf 15503515811)) (node (lf 14966972559) (lf 1112497972765573188) (lf 14966972559) (lf 14966972559)) (node (lf 2023603) (lf 8707745998485074772004) (lf 2023603) (lf 2023603)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1116999920173121560) (lf 1106053) (lf 1106053)) (node (lf 163834346455074) (lf 1135017067730141212) (lf 163834346455074) (lf 163834346455074)) (node (lf 14295916741) (lf 5682227753418909384712) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 8707854098070271393852) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171595) (lf 13087637616) (lf 1171595) (lf 1171595)) (node (lf 1564851) (lf 105564659908672) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 8781713103371979554824) (lf 139103053766813) (lf 139103053766813)) (lf 14093884496544902529118)) (node (node (lf 12416393353) (lf 1035945575126450262) (lf 12416393353) (lf 12416393353)) (node (lf 106115557138589) (lf 74774776905736) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789637) (lf 8781343811501069385742) (lf 15369789637) (lf 15369789637)) (lf 3326245)) (node (node (lf 35736342732825) (lf 1144024266716463128) (lf 35736342732825) (lf 35736342732825)) (node (lf 7896134315035445444742) (lf 98416625713178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127639781) (lf 8707755000186771390490) (lf 139104127639781) (lf 139104127639781)) (lf 3244383))) (node (node (node (lf 1089541) (lf 1035935127148740636) (lf 1089541) (lf 1089541)) (node (lf 516143) (lf 963864888861179934) (lf 516143) (lf 516143)) (node (lf 9076798001593970114710) (lf 8117206978352254140424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8781641079862801956934) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 109964250480692) (lf 11745222791) (lf 11745222791)) (node (lf 8120705081) (lf 1144037462198173792) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 8117261023746805940236) (lf 69825364418591) (lf 69825364418591)) (lf 16980582625)) (node (node (lf 8043618172539877081226) (lf 1135032459752079460) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 999873892053663752) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 7231970431693979353102) (lf 1892455) (lf 1892455)) (lf 3473717)) (node (node (lf 1017911383462019235) (lf 9150296715071022415900) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876611) (lf 135802839924768) (lf 876611) (lf 876611)) (node (lf 110621361578709332567834702) (lf 891816085010481184) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309933))) (node (node (node (lf 1105927) (lf 1144021518340046878) (lf 1105927) (lf 1105927)) (node (lf 7583834159) (lf 109962706878504) (lf 7583834159) (lf 7583834159)) (node (lf 1794139) (lf 891787497707929608) (lf 1794139) (lf 1794139)) (lf 17114816731)) (node (node (lf 14295441555) (lf 1135014320964337722) (lf 14295441555) (lf 14295441555)) (node (lf 4228341787) (lf 1008905280094470196) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161129118) (lf 8191093036038052151308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211529)) (node (node (lf 121506572230797) (lf 6641530511643681980440) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575905) (lf 846775145632071692) (lf 4362575905) (lf 4362575905)) (node (lf 15503794345) (lf 8707854072781503954958) (lf 15503794345) (lf 15503794345)) (lf 3178821)) (node (node (lf 125906229436549) (lf 1008900885000749084) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302181903) (lf 990890335318802468) (lf 5302181903) (lf 5302181903)) (node (lf 202317723713644) (lf 1071977664975962144) (lf 202317723713644) (lf 202317723713644)) (lf 3539315))) (node (node (node (lf 13356032135) (lf 1144021519011135528) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950966136882) (lf 95669055258670) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 8707709954294892953608) (lf 16846151899) (lf 16846151899)) (lf 16980599005)) (node (node (lf 5838725143) (lf 126457260564582) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860061) (lf 9150593983432754987092) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 8707754992490189996044) (lf 15369789603) (lf 15369789603)) (lf 3326223)) (node (node (lf 105014032031887) (lf 864785696656195608) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463387459588) (lf 98415820406798) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 909419) (lf 8191093043734633545754) (lf 909419) (lf 909419)) (lf 3342667)) (node (node (lf 8486285992611741450374) (lf 7084360458003596869660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843401) (lf 1112511166905303108) (lf 1843401) (lf 1843401)) (node (lf 1859795) (lf 8191345250811324891172) (lf 1859795) (lf 1859795)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 107213927710748) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 8265105201110486532124) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 7231754255613330292744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 8117459212916736180292) (lf 16980549813) (lf 16980549813))) (node (node (lf 17985282052) (lf 139651064365182) (lf 17985282052) (lf 17985282052)) (node (lf 1564823) (lf 116561655726164) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 6936615359831718608908) (lf 139103053717661) (lf 139103053717661)) (lf 17114816735)) (node (node (lf 32437673615379) (lf 1144031966183538774) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996946589) (lf 846751500763291656) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 891790796242812942) (lf 125909316706469) (lf 125909316706469)) (lf 3195179)) (node (node (lf 10625612834976808796184) (lf 8265105198911463276568) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 13490512069) (lf 1062934181702950938) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817700) (lf 8781641055673546145818) (lf 138554371817700) (lf 138554371817700)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 878294296917508126) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 900815593589293086) (lf 7449600047) (lf 7449600047)) (node (lf 8120967255) (lf 693629111553441800) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 8781650099156684619868) (lf 2056315) (lf 2056315))) (node (node (lf 9597722761) (lf 1026927929504596020) (lf 9597722761) (lf 9597722761)) (node (lf 12416622761) (lf 900825490267832366) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 738667307118886924) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139654890193120)) (node (node (lf 51129505521691) (lf 126456924340326) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575599) (lf 1071931485487259656) (lf 12953575599) (lf 12953575599)) (node (lf 15504007367) (lf 8707709957593427836942) (lf 15504007367) (lf 15504007367)) (lf 3473719)) (node (node (lf 10773348927599102173218) (lf 7084306414808068325404) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1794255) (lf 120958292295712) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332299202606) (lf 1071960072789655584) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 878304193193394216) (lf 4764803079) (lf 4764803079)) (node (lf 167133284139054) (lf 8264925063722461151272) (lf 167133284139054) (lf 167133284139054)) (node (lf 6241869851) (lf 1071931485487104008) (lf 6241869851) (lf 6241869851)) (lf 9372081034554964132026)) (node (node (lf 14295474329) (lf 1008913531800387648) (lf 14295474329) (lf 14295474329)) (node (lf 138001394393243) (lf 963886881912307796) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 7305757406889440149516) (lf 6510338141) (lf 6510338141)) (lf 3326217)) (node (node (lf 14832607389) (lf 8264843990133075312664) (lf 14832607389) (lf 14832607389)) (node (lf 12953559225) (lf 891811141905858572) (lf 12953559225) (lf 12953559225)) (node (lf 16711753897) (lf 8781713106670514438158) (lf 16711753897) (lf 16711753897)) (lf 3293509)) (node (node (lf 8412526037914533249156) (lf 7084333436405832597532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695943) (lf 882808893070671932) (lf 1695943) (lf 1695943)) (node (lf 2023669) (lf 7231970443788607258660) (lf 2023669) (lf 2023669)) (lf 3424633))) (node (node (node (lf 1188963496369373188) (lf 102266124656698) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16443187381) (lf 98967590142004) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675162) (lf 8191237149027105013768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067049149)) (node (node (lf 14429659287) (lf 138551888470140) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 1117015860944175200) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 8781641047976964751372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293467)) (node (node (lf 122608365592719) (lf 1008900884732313624) (lf 122608365592719) (lf 122608365592719)) (node (lf 1026937276696404162) (lf 806234502782550030) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726115) (lf 7305757414586021543962) (lf 15906726115) (lf 15906726115)) (lf 3227993)) (node (node (lf 3825541129) (lf 7822257242551085383708) (lf 3825541129) (lf 3825541129)) (node (lf 14430150867) (lf 1112519962998456388) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8781650068370359042084) (lf 8389599349) (lf 8389599349)) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 1062970470351863900) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 8707746011679214305340) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268778629) (lf 116561320181844) (lf 10268778629) (lf 10268778629)) (node (lf 417831) (lf 1008908582655885370) (lf 417831) (lf 417831)) (node (lf 12839366271999406669852) (lf 8707754990291166740488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980353213)) (node (node (lf 14429642887) (lf 1026937272601968724) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187765) (lf 806222407751811080) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918533) (lf 6051225688587089690638) (lf 64328745918533) (lf 64328745918533)) (lf 3277089)) (node (node (lf 999903581552427150) (lf 7084387477402337886232) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12027736550504854511682) (lf 990890333842407438) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 7305793443383040573466) (lf 1941613) (lf 1941613)) (lf 3195229))) (node (node (node (lf 1204363) (lf 109961632899100) (lf 1204363) (lf 1204363)) (node (lf 129754989961380) (lf 1116978477548830748) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976631447) (lf 8781280757807751200776) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040503) (lf 8707854102468317904964) (lf 1040503) (lf 1040503))) (node (node (lf 1171471) (lf 1035935128356700206) (lf 1171471) (lf 1171471)) (node (lf 9076653869361316282518) (lf 1008923975818674262) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232471708) (lf 8707502790911056789516) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9408965512754617893054)) (node (node (lf 10404369013426366930962) (lf 1117015865977405536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298023808194401632412) (lf 1112496869227397128) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443547813) (lf 6936714440123032567822) (lf 16443547813) (lf 16443547813)) (lf 3178801)) (node (node (lf 1335331) (lf 6420178592157042720796) (lf 1335331) (lf 1335331)) (node (lf 1646789) (lf 90167939727392) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 882795691481792544) (lf 1957999) (lf 1957999)) (lf 3408231))) (node (node (node (lf 13221568645) (lf 1008913529518686238) (lf 13221568645) (lf 13221568645)) (node (lf 104465350049934) (lf 8265006123018195828766) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120868889) (lf 8117261021547782684680) (lf 8120868889) (lf 8120868889)) (lf 8523833403)) (node (node (lf 1204243) (lf 878307492936286266) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 109962840637486) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 999876089398689804) (lf 140202699612375) (lf 140202699612375)) (lf 3162371)) (node (node (lf 51129505521677) (lf 138551552344176) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 1112467182681440268) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 8707745986390446866446) (lf 131407143297191) (lf 131407143297191)) (lf 3195197)) (node (node (lf 99517145063587) (lf 783720903631814684) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925339) (lf 130853897093152) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 1071964470836232224) (lf 140203773255855) (lf 140203773255855)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 10134560903) (lf 10134560903)) (node (lf 417811) (lf 109962437984296) (lf 417811) (lf 417811)) (node (lf 8255135771) (lf 8191093033839028895752) (lf 8255135771) (lf 8255135771)) (lf 68726792364093)) (node (node (lf 14295670941) (lf 1135014321366990912) (lf 14295670941) (lf 14295670941)) (node (lf 1126004372998078618) (lf 1135024767264325718) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321437) (lf 7305793435686459179020) (lf 15101321437) (lf 15101321437)) (lf 3293453)) (node (node (lf 52229017165851) (lf 774711505085333528) (lf 52229017165851) (lf 52229017165851)) (node (lf 680003) (lf 1112510063635562508) (lf 680003) (lf 680003)) (node (lf 136354744303784) (lf 990876586591125530) (lf 136354744303784) (lf 136354744303784)) (lf 3260743)) (node (node (lf 11745435815) (lf 8412499009715336232988) (lf 11745435815) (lf 11745435815)) (node (lf 16040714439) (lf 1112518862949941308) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 7305793448880598712356) (lf 2056439) (lf 2056439)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 1026927927625547800) (lf 548883) (lf 548883)) (node (lf 828755251310133384) (lf 9298023790048298139676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7852499029) (lf 1062971569863491678) (lf 7852499029) (lf 7852499029)) (node (lf 7852433461) (lf 8707755018878469062716) (lf 7852433461) (lf 7852433461))) (node (node (lf 110512261243017) (lf 125357413204068) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515687) (lf 109964049088576) (lf 1515687) (lf 1515687)) (node (lf 123709890978005) (lf 8781641045777941495816) (lf 123709890978005) (lf 123709890978005)) (lf 139104127525053)) (node (node (lf 1677910025) (lf 1135023667417153620) (lf 1677910025) (lf 1677910025)) (node (lf 139100906021045) (lf 1112473779482869768) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426148) (lf 8117261024846317568014) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195173)) (node (node (lf 35736342749209) (lf 954873082366558232) (lf 35736342749209) (lf 35736342749209)) (node (lf 127008023060679) (lf 1112518859862933518) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441600868458) (lf 8781532969282489057306) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342685))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 9372080982320913285148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951382) (lf 6936615357632695353352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089207) (lf 8781713136357328388164) (lf 2089207) (lf 2089207))) (node (node (lf 1216014783430770703) (lf 1144021519413788718) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639541) (lf 1144031964640034902) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 6936669403027247153164) (lf 69825498701855) (lf 69825498701855)) (lf 17114800353)) (node (node (lf 8043492070650799079562) (lf 125353654616164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 990866692798906376) (lf 4362592315) (lf 4362592315)) (node (lf 130307497435301) (lf 8191093037137563779086) (lf 130307497435301) (lf 130307497435301)) (lf 3326257)) (node (node (lf 11208532131) (lf 900806797361922076) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 107756703342624) (lf 745551) (lf 745551)) (node (lf 62129856897071) (lf 1062939679260966944) (lf 62129856897071) (lf 62129856897071)) (lf 3195245))) (node (node (node (lf 1351813) (lf 86870747643934) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 1008893185466564638) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900407449786155032) (lf 738665108095631368) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16980599003)) (node (node (lf 14161207443) (lf 1035935129162006586) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 7231862344203410636812) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3547567)) (node (node (lf 12684861595) (lf 5829873772398985314328) (lf 12684861595) (lf 12684861595)) (node (lf 9371810785588751483038) (lf 135799081533452) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023721) (lf 8707754993589701623822) (lf 15504023721) (lf 15504023721)) (lf 3350935)) (node (node (lf 99517413531813) (lf 109962706780188) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695823) (lf 1112496871106445348) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 1071965570347876384) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3424627))) (node (node (node (lf 11208351879) (lf 107213658914856) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 109962841129006) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 7305757404690416893960) (lf 16846135515) (lf 16846135515)) (lf 14020088513050138345532)) (node (node (lf 954862087250788484) (lf 117661167083606) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 68723839311931) (lf 9150548947436481200212) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181492323) (lf 8781532961585907662860) (lf 7181492323) (lf 7181492323)) (lf 3244303)) (node (node (lf 52228882915343) (lf 783720903363379224) (lf 52228882915343) (lf 52228882915343)) (node (lf 1859779) (lf 1071955127001006092) (lf 1859779) (lf 1859779)) (node (lf 8255283307) (lf 7231862351899992031258) (lf 8255283307) (lf 8255283307)) (lf 3244363)) (node (node (lf 11745419399) (lf 9297942725255005323292) (lf 11745419399) (lf 11745419399)) (node (lf 16040714383) (lf 990899682174271556) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 8117459195324550135844) (lf 2056419) (lf 2056419)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 1135014318682636312) (lf 1138821) (lf 1138821)) (node (lf 163834346553390) (lf 8265096193911231774748) (lf 163834346553390) (lf 163834346553390)) (node (lf 14832804037) (lf 630578716770140168) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 8781641074365243818044) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269899) (lf 136350985707640) (lf 1269899) (lf 1269899)) (node (lf 1466535) (lf 1116998272247857216) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 5682236762817187397644) (lf 139103322218709) (lf 139103322218709)) (lf 14093884496544902529086)) (node (node (lf 101165338640520) (lf 117660831318102) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472885) (lf 135798813097992) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 738668406630514702) (lf 15369789605) (lf 15369789605)) (lf 3408169)) (node (node (lf 53328528777241) (lf 7896161310237346398232) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486430125394151096454) (lf 135800021057562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900350637) (lf 8781541976481743814682) (lf 130307900350637) (lf 130307900350637)) (lf 3277151))) (node (node (node (lf 872488965) (lf 107212853608476) (lf 872488965) (lf 872488965)) (node (lf 385039) (lf 1008900885134966814) (lf 385039) (lf 385039)) (node (lf 6510272597) (lf 8190993954647226564616) (lf 6510272597) (lf 6510272597)) (node (lf 1693419988264583224) (lf 8707863110767084290118) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11745353871) (lf 963877534721294388) (lf 11745353871) (lf 11745353871)) (node (lf 8120639529) (lf 138550008840304) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 8191048000041778364428) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980582593)) (node (node (lf 1286173) (lf 1135032463510175844) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 1112511162878771208) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219110) (lf 7305757407988951777294) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522869)) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 876635) (lf 108863664209952) (lf 876635) (lf 876635)) (node (lf 110621361578709332567834670) (lf 990895278289027104) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342701))) (node (node (node (lf 1006706695) (lf 94569275416616) (lf 1006706695) (lf 1006706695)) (node (lf 7583834153) (lf 1008900885806055464) (lf 7583834153) (lf 7583834153)) (node (lf 6376104027) (lf 990866690986475528) (lf 6376104027) (lf 6376104027)) (lf 17114816699)) (node (node (lf 14295474323) (lf 109964250579008) (lf 14295474323) (lf 14295474323)) (node (lf 8254873627) (lf 109964048597056) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918370892693662) (lf 8707601870102859120652) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227913)) (node (node (lf 121508719730843) (lf 6862891440528599253016) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543137) (lf 882803942651101196) (lf 4362543137) (lf 4362543137)) (node (lf 16711983305) (lf 8781641049076476379150) (lf 16711983305) (lf 16711983305)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 94568469889052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449862223) (lf 999889283538378788) (lf 7449862223) (lf 7449862223)) (node (lf 1007733) (lf 1062971565098647584) (lf 1007733) (lf 1007733)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 95669055479854) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716797751741530148) (lf 1135002775152721966) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 8781496930589865377800) (lf 14967070875) (lf 14967070875)) (lf 16980598973)) (node (node (lf 10268893331) (lf 13422690371) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 1008923971792142422) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772475619) (lf 8781541968785162420236) (lf 15772475619) (lf 15772475619)) (lf 3162395)) (node (node (lf 122606218076303) (lf 109962706747416) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459221259480481796) (lf 78073311789070) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876643) (lf 8707601877799440515098) (lf 876643) (lf 876643)) (lf 3162451)) (node (node (lf 1384489) (lf 810733702350274588) (lf 1384489) (lf 1384489)) (node (lf 15034073288) (lf 1062957276212330564) (lf 15034073288) (lf 15034073288)) (node (lf 1728691) (lf 8707854084876131860516) (lf 1728691) (lf 1728691)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 1008892085954936860) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8191246189211708604484) (lf 16443547861) (lf 16443547861))) (node (node (lf 17985404941) (lf 878307492130979886) (lf 17985404941) (lf 17985404941)) (node (lf 2023615) (lf 123158725492832) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520916) (lf 7231763265011608305676) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17114718431)) (node (node (lf 50031738740763) (lf 1026943869671735392) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100905971885) (lf 846751504722788360) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 990869989521358862) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 10625756950164884652056) (lf 9150548914451132366872) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514274869385) (lf 1062934182441615386) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 8707863086577828479002) (lf 130307833233580) (lf 130307833233580)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 783713205909569566) (lf 4630618117) (lf 4630618117)) (node (lf 7449468943) (lf 8264925058224903012382) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 6051225685288554807304) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 8781713149551467921500) (lf 8523849851) (lf 8523849851))) (node (node (lf 1171597) (lf 1035935128759353396) (lf 1171597) (lf 1171597)) (node (lf 12416622745) (lf 7822284274044454305838) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 846753699786391564) (lf 123710025195735) (lf 123710025195735)) (lf 139654890193088)) (node (node (lf 33537051025421) (lf 1117019164512288870) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575583) (lf 1071931486091722760) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 8781496933888400261134) (lf 16040911047) (lf 16040911047)) (lf 3522871)) (node (node (lf 10773348921001831055364) (lf 8412471988117571960860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925327) (lf 120954265763872) (lf 1925327) (lf 1925327)) (node (lf 110621361574202983892762670) (lf 891820483057057824) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3309935))) (node (node (node (lf 1543626759) (lf 878307491728326696) (lf 1543626759) (lf 1543626759)) (node (lf 167133284139048) (lf 900825489865179176) (lf 167133284139048) (lf 167133284139048)) (node (lf 6376087635) (lf 6936714436824497684488) (lf 6376087635) (lf 6376087635)) (lf 2072701)) (node (node (lf 12147957893) (lf 1026926277485690944) (lf 12147957893) (lf 12147957893)) (node (lf 855787295844221082) (lf 116561655234644) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051105) (lf 8117414146134136815628) (lf 53332690051105) (lf 53332690051105)) (lf 3178765)) (node (node (lf 121508719730829) (lf 9150287705672744402968) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115624304824) (lf 1112497969007476748) (lf 106115624304824) (lf 106115624304824)) (node (lf 136354878750920) (lf 738675003700281370) (lf 136354878750920) (lf 136354878750920)) (lf 3342661)) (node (node (lf 8412526040113556504708) (lf 900815593455075356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1827023) (lf 1112496872717058108) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 7305757420083579682852) (lf 2056437) (lf 2056437)) (lf 3449251))) (node (node (node (lf 1188972292462395396) (lf 107214867365946) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12685058213) (lf 1135006073687605300) (lf 12685058213) (lf 12685058213)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (lf 16980549869)) (node (node (lf 10671546515) (lf 139651400097918) (lf 10671546515) (lf 10671546515)) (node (lf 11658630518499585720348) (lf 630578718045208584) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876069) (lf 8707863078881247084556) (lf 1876069) (lf 1876069)) (lf 3326235)) (node (node (lf 855771350710796430) (lf 94568201453592) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954873085387358340) (lf 1112479277443743758) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16846266603) (lf 8117414153830718210074) (lf 16846266603) (lf 16846266603)) (lf 3277145)) (node (node (lf 10920724715757726105608) (lf 7896044218846057807900) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698586323) (lf 990900775847247923) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 8781713118765142343716) (lf 8121131109) (lf 8121131109)) (lf 107213927677976))))))
set_option maxRecDepth 524288 in
private def p33577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6927e8c05d1f3939d614485db1cea1cea0f0c209054d07660f0801b03b13f3e30c86909f9b0aec16280e89f970ffc23e4fc982e20a9a7e3c46d0bf13f1600681269f8700fc365420d841a0a9a7e0c6cd0df91cfe14487530e7d3d1e3608f470d853dfe09286f98fce1be2383cf7f0e0d3efe01680ee93b30b0c1af49d193a2184422189d89f7b1224758c1a50f0f3ac43c34fbb8ace159427885489f73104c2fc4fb7808a082c0f04fb5845607821bfc36906fd3ece6bf8cbf195e04f466f4d7f9f6604e40a38d7e9f6736dc0a08d609f631b54370c7e70dc13ebe1b683cc9f5b0da402983809e37025c78d4e5184d639423c5c78b0f7a1d6a7d5c46b09413ea6222848a9f4f199c2c74fa59d2609727d1c6a1048a173a7d0cf4509453e461188f909f2b0cfc7ca818685c709ac1a282e29f3f1b843f386d51f3b044403e4f9b9f36051409d814919693e6e7cd814b028632aa7cdccc5027e359a7ccc8591102094443c4f9784d60b8a7cac29106bd3e4e2fc8f5b06de0f327c8c00504293e3e798819c9f1b0d5412e47a98fbe1ea2397c74f0e5d3e0e00a8f829f170ff42fc4f89822201ea3e6c7cd0bb53e067c081269f0f01240a680cb01e13e1601181da9f07008c0eb4f81801a086279bc13b1e6d3dfe3de86d887070da41c14f7d89c6121a7bdc3f515ad3de608880809eef04e47bac16709c21b5e088819e81071f5c36b8081810600040404f73874e0fda7b8c40d1da93dbe72682c51edb0a741af4f6786d23d9a7b5c0f91c993da63728f3103493d9e02883829da718cc7694431899e18cc08284309ecb079c1244f638eae1c0a170c26b05c11bde37b87e50e013d8616989aa8e171d3c3854f5f9eb60f32768c6331da13d76750865c9eb7160c2c085f89eb32a0405189fa9eaf015403e4f5586aa06827a9c2bb06bd3d4611589cc9e9f08e412e4f4d846e02a27a5c6a509a93d2634f85ce9e8f18443484f458ca20b827a1c36f0bf13bc6270811103491d1e3f387468e373bc438d4f41858a0d7a793c3b11e4d3cfe74887ac9e7b13840d04f3b8462085279cc36907523be23a4c7bd0e913cde16983008dd31d3c3744f3584e2042c0744f338d36173a798c7bd0e0d3cbe394825c9e5b1c6c3f287269e571f9c3c34f298c6610c2793c2d3042d3c96235869f1e413c8e2358f2189ce135278fc14909113c7604b80cb1d4d3c6e0658477025d3c6601b809c9e2f18cc31784d89e2b18cc31784ce9e270b4c6de4f11806e01fa18ac31501d51bee3de86fa8cef19dc34085f89e1f3c1404e4f0d8cce052c2c78e59013d3c2e2c78f098f6a1e32783c26f04da00ca782ce590b1d3c0e0fd81ba9e030d741534eff8a7e0e741cb4efd8cbe163a396c7990e593bee106811501213be6028841706fd1ed63cc87b489af0b2408b44d389ae0ef426942df820210ba142c26b061a0a1416f804f0392032c0194ef78c7e189c2d886969deb06a472b4ef3815601f4375c6eb1de31f943694eef813a1b843f386d500f91dd63ba83b89ddb1b8c03f8eeb8fae1b5a774c24703e21722773c3c90782135477084ce9dcb1bb43d7c7e70f5d3b8e1e083f70126025404580c49dc3025c04a833f020a05fa16cc26305b11fde148828d02fd1d463a887f58fee1fd276fc1dd04513b76231816f02453b6e765809c9db31bb43abc7e70ead3b5e72f86de9dab0d8c766c03f1d9a026a769c1051da30ff42184ecf86c60274766c3751d971ba43a7875e9d930a840bf4ec78eca1f5c3774ec587aa018404f8e6301553b0e276850c9d83050461e4ebf8a2617e275ec18504e93aee29d85f89d73079c1234eb78696173239bc3471d6d1b3e367873684eb098413a47198f921c6275bc09704d6195c17347dd8fbe1f720c2c7330fb506060c0829d03093ad60cf8eb38dc23ac63f387029d5f36e43e5c2d31ad11eae3e487aa8da31b443e585da8e671fb439947398da21ce414447a58fee1e923e3c7c90f8d3ab62a082a6862b0c540774eab84d618bc32b85f89d5309a4142424d812600a400b81dd03b60c7c115424b84960a6c12649799302110c4bc41f5835e07d2753c471025d3a96135865105c93a8e31980fd07fa10ba750c26b05bd3a7e30d86909d3b1ec43acc7d70eb13a6e3ab87e70ef53a660268380872f0dac1cb49a18bbe17c420e499f81fa045a4cec69f09d2173c1e384ce933726744cd899f086e26824cec997133a10e44cc4997887a110c4cb4e97813a3a5612d8e938dc21f9c3944e918fca1c6a365c09d0dc61b2c3ac83769d1f1b94746c7bd0f153a2e1b1850b00820dda744c1ed03d61732391c6190bf11b3636687229d0f15ec1e64e858eba1c4e3cc87129d0711cc2fc4e818af6167a38ec7e70e3939fe11f80ac9cfb02b472dce5b0e3939ee23b83cc9caf00f472b809c9cf301040fd805d00fd39de2ba823904290b2e165820e9ceb1fb43e647618fca1d82739c70f0fce1b52738c5d30b1939be2b8858c9cdb00c4011853f072d39ae38d87e50dbd39a603080ac9ccf02b4732c3b10429398e36f8e618fca1baa72fc7e50ded397637c8e5b8fce1bb272cc7b50f321b9a72bc1bf0dc61c463eb87109cab034406c80329ca718c40f482a69ca30d1c32b82e29c9f0fbc05d4e4d858a045a725c62f0b8a39260f885489c8f028c1174e4581fa10ba721c4ed0a6d) (ReplayFast.packedGroup 6 0x77287acf5b1cf543ce2b882191cd6027a878cfb11fa143be72d80ae9fd30dac7f450ed82d6138487190eb833e43a679886f0a1cf1b4c73090e2a1cb044c15350e387b205ac0554e6380c20f540b281390156398c04d50e18d12106425250df8af639ee04b8e7aa1bb1e8425250db894a04cc86cc3450f41435e088901aa1ab430404d4f2587ce3c92869c5211d31399e02480a485af08dc0d48e6685ab0b5416b8e74a1a314fc2b150cf8442012c0524fe98af63fa2866c5211fe1432e2068ecca1930f640b780ae838f025c06580e9038e00ca863c0e90c4603aa862c65105c5430e04e90c19d960dda85fc57f217b15f42fc50bb807e42c285cd0951cd142de07480eb216b188c75450b3871608c429a85cca163265c04e50af8eca1e22856c423071140c62ba81a9206142ae2ba8f190dd21dd2854cfc70bf215fc1e65099806e4262853c4ff06ed42963b58792a14707dc03f50a180a20e02805c57b07ce402a84fc6eb00f5422e1ec908aa13b14bc7d6509b83f642368468fd49d8f0e2c7638e68a13310341ba875f0dd23c62788c03703f63c6437386e30e263bac3ac8f1101020dd4004810b080e06ec079c27101db03cc00c80eca12f07ec78c8fb11e21425637686e101390dee28c852b06f63f1c25285958b2a0f32849c4790bf1143e3d387910a1d3ebe34486791f8e3ebc2fc509186861e82847ce79211b3ec478c508b82de02aa4cbc9970dbd422637080a0a10f19fc2fc50858d0616724cec6e70dbe1b34730899ca10700f40d480a1210339ac73b507f8fda1bb4370809ea0fb1004263842ea0f71b7c050507980a614bc1c146578d8a1b0c32586a6868f0d1c32b86a69d7f147c75f4fff8a1e1e8c3b74e659cca3ffa144c7ab051141de7358214a0eb0ff4217500187b64002839cfed06e9407680e8784a0e31174093506f88ae121a823c457208d41b63af906b8dd2026a834c38920cf0dd4832c7610ea9418e3b0838aa0c30d0c7cb505f897241763cb8766a0b71d648155059809203c282bc75906e9415634f84ce81ff03fc0818032a0a71bec37880aaa0a31154250840706e9413e30f8532a09b06a410a504b8bea14ca824c53f0725411e26e84869cf70fac73d5045846e402437680aca0131c742b8823720121daa821c6d30ec20e22820c2371cfa3fda81fc00506e940f639d87aca06f40dc10a503b8f0a121a81cc3bf078e135281bc7250ee940d61e385c8a00706c480150338f3e1e9a818c241042940be22b8774a05b00fc815c40d06e940a60d78032a04f10542fc50258b1e14c61db84888a3b147429885f8a0471efc2dc501d9cbe117480e8122a043115c3b5501f9cbe1174093901d801e1cea80dc05700f940661678218a02f032c0975015806e026a809c051082e0e0a808c03f06e9403e2118efaa01b15c439d500b8a7e1732804c0110429401e02b80aaa00b0f9c1ca50038a2e14ec27e500180ae39fa7ffc05701593ff611c8a749ff70fa403880ba9ff308dc0574ff78ae23fd611b82169f4713547d0c657068e0b827a5c23f1cd13d260b78edd1e8b001c0554f338ad608fc2dd4f258a7e0e5a77fc0710f393bee03083889c87015c36f8e610159267605680090429265e73087ed846e39a23f5c7a70fcf1e6433647e580ae1f7e11b80ac8faf09ac7d047d581f2045a3e9c3eb13391b2e1b186ca8fa30fbc7d147cf8b063cca3e6c0431df51f261f58f488f7b0fac7a547b98892265a31bc6291c8514e631485388a6f18a429b437586c60dd21bcc36306f10dce1b1837286ef0d8c1bb46258c4a18da34cc6270d311a5631386948d2f189c34b438786ca0e1a1c6c36507190e2e1b2838a84e70984139427784c209da1c4c36507111e861358f448f3b0f9c77f475387d63c923a1c7530e851dc63ef87708e9f1f7c3d0474d8e9e1d32392c74f0e491c563a787148dff1d3c37f46f58e9e1bd23b5c7e70ed5004e3f380128e1f1f9c38744698f3a11a23d1c7c90f451e7e3f687cc8f331fb43f547918fda1e7a3a0c7ed0e811d2e3cc874a8eff1ef43bf477d8fae1df23b2c7d70ec90fee3f283fa8e771f9439d46c78fca1b1a3c1c7e50f711dde3f287908bb71f542ed47738fa6176a3b8c7cf0bb51dbe3e885da88d31e0c23443fb8eee0fea1dcc77107711db63b783b88ed71db41dc473d8ee60ee239dc76b07710a2639e82888d931cec14440138d92004a363c6c700253fce04b8095030139a61ea8e689fe3011c1c04ef7866e3bda16fc40305bd3a9e04b8ea68263025c098412d812e04b2099c097026504d604b813487330dac1cc439386d60e4a727c0951c9d02ee04a80ba85cf09ac17342e584d60b92353c62f0d4d04be04b812e880b0db420240a581260292724c6311c9115263188548872b0dac1ca44fd86de13f21bec36906f90e061b48380836b09b40da4e6d87ce39b2722c6331c8910b6319842c886b18cc21a442f8c6610ba219c63308653a661b48e989fdf101c25047978f7a1e5a7f6c7570da93fae29e85f89fd30f9c1e64fc788de3f1a7f3c42307720e243b687e70ec53f961de84a08f7f1e643df4fe38a2a14942fc4fe1809e076a365c03f0a161b2a033c06700d20a9a7efc56b0b753f7622a849e9fb73a742c64fd9887601f277cc3691df11b763a786dc9faf199c2444fd580ba3c427e9c11109c6)) (q (ReplayFast.packedGroup 6 0x49d622e813d024549ce0a484df08ae3f5a907c1450141457e22b87771cc2137c871816b00aa457a77dc7611cc2018477d80ab083e483a938c05d071549be0fd807e9fdf04dc7f7526d806e49ae0a3910e8f170dd43c58484a4d30ff4933c105085d499629185a4a4c70e6c1bf5261828e497e244925da0d61e3a92dc4e907ed482e90580a0a4b33b5c04d525788d6139c8d95255828e494e905809e8d2b18fc34a525182ee04d2927c13f1e910e0e02683828e73016c39c4fbf809e3efc0ef4aa39566111c551524d8076435a925c0a3045549261708132a48f05d41705245827247ba921c07107d20e52824c3e72091490607e8f28a47f0a741468116a42f0f5490b523d8112159a91dc0c319c543de00a90f69ddf015c01b8eeea473013c0779237805a077291ac41f24670f5477d408381061b8a56ec42315b948c60ae80eca45f038406a8032a45b10bc3dc4069835e0f0c1e4804500d200ca54cc51d1503014c1c14a7994f22a044e482eb13992a0653c82ed05e229ea53cc9cb14f20bdc5404a7fa45a2a6453f82eb151948b69168a8105e629ea916c2ef05f229e207dc0fb01ee00ca915c03b00f948a601f809ca0b309a41379058a44f1a1c2534f499cbe39841ec8f48a113144c7e3499ba192266c37680032111435601f90d4a44b0404019522380ae02a2910c3c70b39452e301914aa43f1b3c3f94ecf807e3b3a90ec3c7077a486e318862f0b913b7602b807e9cbb01cc1cb4af5809e03a2577c3c7077a1ac42e44aed84ba469c734499ba192397476e47b993361ee4576843f08762bd2576caef088a2be23dcc4470f7211045765187809e03b40758269230d48660338090a42f0f446ac52158dbe0272909c3e107ed48462e9858ea41f058c268516ba2d61b92906cf450245482e7478486a41301841c552078272027a902c03f237d480e746848c9e0b3c1405052018f16122a3a6c74d0f1d47fe1e88423224547f620691fb86ea1e2c24351f9822a09e407451f78dce1bcc04e8001015547d62b88218a3e701741c451f1828247be01f809a826311dc09851ed80663c1c0f582a6a3d7193432783cca3d30b3408b51e7816e061a19bc3370d2d008e00a802303bd479611c8216a3c70e940358f249f870d8c7e151e18c8e0b627cbc33b1f2d477e31f8696a3bb0be413a435986660d62094c12905c5476e2bd85a0a3b305bc231918b0155475e23583eb0799475601e809ca3a7000404d51d1869a1a9a819d0330a6d473e39d87ad0b1d1cd638c8734a28b451480b51cd88d646ba8e5c3c7094147262739054a38f01240ad80a4a04f106c81351c588ee470e0a69016a38300dc8dfc147013546f62388132a0ab0fac82a51bb87723a3424251b98c5a158285ec5a50b3e193485e51b7a08e115c89f51b582ca02aa38ac7150f6d46ce341849ea36306a40df51af87da13428d6ce59013946ae22e876aa353062c12e51a79cc21c9a8d2c2371cc23a448a791a38012455a7afc36b1ebd46862a182a6a33f1d548cece6122dd466e0108090a33311dc0c3519780ae46567fb82370d9a1bcc0545193807640aa8c8c3d52081463e376875706e946362bd85cea3171bd43ba4f1b82ee3c6a8c4c3bd0172405a8b0c62122c1461e06482a6a047408c39e5185801201fa8b3c03b22cd441e1189106a3070b8432c83cca303429425c514d881a45328b6c73b22d945fe01c9042a2fb108c25c51518ae21dd437f872522a13a1674281bea2f700ec2068f7d0f160dd28b3d1671cf145e637c871d22a34544091517788ea11cc28c51758ae240f42c647e38e7e1f8a8b9c0410a160de28b8c45d1ef945be03083d501551db63b2876ca2db1e147be516b9d1a3df28b4cf7d0f0a1e2472f87590246000c1ba51678daa142c3ab8376a2cb13840b583d900c2108c25c879b22c71bd4871516183a63aa2876c11121d943362b8876a87570eac866515f8972107c1ca4f5f87ce3d7a8aec23f015d456e11b8212a2b308dc8abc5710429455609990d9025d454e10581dca29b45341ba5151801a08528a7c3db1cfd45363c5906ea2970abc3125149854209228a3c4a30942186c32685f8a28b0d1409951438f3219aa8a0c77f0ecd14ae383819e8a33146429585f8a27f3a341dc513d8dda1ebc738513ba0de438c89cc6f50f1d44de8188e5b1cd144d621b8388a2670f54898c165200d43b602b90ec9efb10347be44f983da13e40da512f8a1639c2896c043082e404c07580f10c420454754512b82c6405a894c105086539c62b58e709d370dd474d844c841b0814106503b88ba440c26f8e5f2075449e231912587ae1cea891c13908c6059c25c87930f2a1be43b28123000e0e22890c4050bf1432e0a390caa23f090c12282a6a23b104c85f511b801239da88cc43b033d445e0bd817d054d44562018f28a0df137c8374a5784a2295a889c1512223032c099510fa2123f42821cfd100ba0f442119042a21b0f34099865905c1442e235849ea2131b543709014884f109c202510782c602ea0e6c1cd006544161468182a207059c2318122a20315d410a50ff80da01bc15350fd80a611ec23c851d07053f260ba8fc8a1bb032c86e9016a1f742fc1e650dd826605d486e50f988ba059409186f7033d3e7e02b8f9ea0a711740b290530245432e1b290caa043408437650f78046) (ReplayFast.packedGroup 6 0x4042144e8580823a1280fc143203d47661ec91d8a0a704f482941c7809e071a87cc13d21f1448e1e89122a1df0904877528782824a1a93bc3d124ed458e1ea9162a32301848c8503b827a40ea907c03b1f393cce2e98f329e0700e4781488d855e22321d9c0110765403e1ea900ea3f300dc90751e7808647e21fdc34923cd0d9e1b383faa2d713ec8b5532d86664b9a904c3d524114a063019280a6570f7c92d51e981fa47a27edcfdb06ed4bbe18b92eea65301341bf532781fa3b42801c58120050b7e31982dea64b0efc2d053238a6a4a5a3f8c27f03b11c6638c87f09cd702747358218a25704dc895532181f2061a98fc6830945456e01f915b1cd6027298ec4eb07ed4c6e347930ea633174c2dc529d88ae12e28f8c20b036945ae32c8584a0e345ac902442981fa10a494e4ed7828247c476b826704c641c275bceb70b914a36027928c83830994130803d03813fbe8088fef23dd4c5e02680a49e3b054478e531587523fc2781c26504c23c0a989c26504c200f40dd531184c609840a2835505fd456e131826522b548ae02e922aa61f11c40ab84a4a61b13943eb530b89c2108c1e884b8a6130f741ca530787ca0f32982c7110e3d4c0e7ec8388a603103482352ff81a600ca248c49107994bf62038ecea5f711440fb86350acd4be602b90e2a5ef115c24452f5828e3dc23f4c45f0da31b443f4866ca5e70f347a1c36d1e854bc636e8fd0a1cf015c8738f9ca1b7056c065847121b6470a974c14d1e354b8603d8009037d3eb611c91b104b61c443954f8985ae3e22294c3a70a523eb296fc36508ae0f4439d52db89fe0df2949c6930b9147860269028a15b01742e3509180a240a61d3852107013ece02e86df1dd31d842e34ee187b2457a742ce8506ed24be0fd8057007224ba75cc16b07b2137c22b92929273032c09a4935806e435a497c07f05af1b4c73086d50e3a0b5a48fc3a71df1241e1fe842c91bf115c89248cb880e01441bf48bb89fe22961d390a08ba30c4484845cb8ba20efc2e5488da5e206148a54869819604b2424c36b00ea40a22e3c3d12159170e2e185c7079920c6320866c8ff31814320858b0cd51fce30682748e6f3e6c7d946cf856e18921e0c3cb07820254774824a855309fc0ef424d863203c200bcee1002e232c446873712724b7c49a863f012608ac11482e906120c340db88df11760ccc154860904e61cc436787f50fe6477c33585d3125d005e770824d11be005c446809325b5005e12688df1dc2024c0148017004e0254446822b04520c640ee80c5011203a2126c88d125e3b8412687f8901b17f4312424d859e024c0148017012a08ac114824d101a0c740ee8255114a0d2c75c424d81260934114480d86a20c9412b81cf10d109360498095018a0f0412686ab011a0fda3fcc32f06a23b8404983c1012a24e497487f90e661d04406883105da478408c80c5045221247f984e90d820fdc046824c901b3b84049880d123e241c49a82ef04560c7445d82a91dcf182413a49078642126c773480d86a23b8404984db0d820c841168ee725c2127406d8907088a2032974c647065e02549748697114a169c1254ee1812e0f2c2ce86851d4a232c3418ee111be3b9e04b809302c220c41768fb29dc3025c1e5859d0d0a1a0c04986b90d5a247c49c81611dce3b8441888491dc63e6c257880d032236e2978c60304e54bbe15d92ed8c3a3aa2975cd1905a63412974c5b10c8e0cda16cc64105b14b9e31f8698a5cb0d0c17352e38686173a970c0930052005c11581dea5bf025c1888ea4a5bb04f49484fc59d22397c10b8213076e3f12877c3db21de40c22ddc3db0b754a1e22e92871dae027a770c097012a06041e483c11dc21ae435684cea5b70c4c11552d989fe435296bc3a11e494b3e96781229ccb1b7c73086e70d9a399296ac2c10c2e3aa2859c3d521654b4e18f84a4860704fc16980a106064b463a486e4a59f0ebc05552cd9dd601ea965c36b06da4902964c137202d4b1e3b486f50fd93a4e12f8e93013d4a4e94984b8a58b1bd43cd412788ba0b4c0938fc123c94b0e05791a704b945f622b917ca583051c04f52bf84b60ac412e52bd82be4a9a95dc14b013d4ae60d48e768d1b1a342fc4f2188d60f7c79052b785b6092239cc0590e714ad60388032a567128c25083cd0d1a19f42098f42a56306a410c52af829a0292955d001047e4aaa7a6c1651e994ab63ef92aba34e096a953c04b254d3d3602b8f4c82eb05d4065910ca5530d540a48fd2a54f087405251e58aea4792952c2c9041d4a8e7758f78a53315d40d485b9253208522ddc5bb0159407e1698575203d4a8608581a4a53f0f14019529da18e10740754f85802a3e122ddc6f30f7e16ea94dc3d324e14a6639287c0a52f0f741d1929580d60e5a949c79b0dea02aa73fc6d31cc239fa74ace95013d0ece1d9800f076a049c16986fd0d9a0862093c2d30286049a948c16503421c0c38086f91cc202bc05483af000e048a947c1491ea94a3613f81d6a51701c47925289829e3c6a943c14102454a16747809ea50714b428d85f8a5030abc13b527f8cce15ac782527d83c649ee27685389df70f5477d52798a46088474050b380c239843b090b301590ee62b882d307721cf437d86cd024e00348fa5163a01e01848b18768a4ef0174211905f0711))) (q (q (ReplayFast.packedGroup 6 0x1b3473091a2a83f1bbc3b2900ea347468c056541d8f423e84360527f829649fa278c5670aca13c429953d9a7b21d52a0dc2d3027e3f1483d4fef8dc21d5c7f754198a4e145c2fc541789d6484a5ebc03f093e128c203813717ad505623881570945120632f84810d8a0d440d2534b84fe4d2a86ec15108e24372981c05d26054d5e0a8935698073c0c601510b89ca442aa09c27f279d50460fd808323a93f66585805d1fb1503e1eb84b8a6ff13849bf5119886e4462a06c139033d4bde26f92f6a8170b4c7e2506f88ee41baa04c13f027236ea913c15d244d501e1e88ad0a80b46b473854039f923fea92cc13924b24ffaa00c6e923a915ce1b781b1006511862b984610e754ffe09c91028b5716ac25b53fd8c3214ca368c4650da14fee15d82a6a7f313fc2b353f7a60a4dca9f9c40d27e54fd6206845d0286199c9f9d20123254fc63aa9192a7df033420e53ed85a647929f5c00d206d17162e28560a04715ac81153e9883e058c94e53e784f603b29f2c2390aea06a481b53e3a19a1e4a9f0c667028612229efc33d04914f7616781d4a7b70ddc74e8590a7b31d8485653d78ad6237a9b0c66726c149ce0b18f1c8def0ff472280e884cf04ec13386f726f13d3e2e98f4e9d63137c93981491d614f5630f841ca7a7056413f928d005a2bd28c2c56b07a61cea742c03b1d16142c0fd875f1d0a1b748c253d188ba45ea8e7c667239d4f3e03e807f279b042c0fb92388e9b1d341825203a4061d6a9e5c65905c90e662a38398a79304ec133c2d304cd3bf62358efca78f1d5c8c953b18ebe1b747bc499f85be03c407582bf133d3bf677e93b0a78b07ec7bc53c3836213f29e0ce9d277f15c42c7534d84724d329dec1f703b94e4e0889392a7770b4c09d89faa77304ec0d253b7816e172a9dac53f07314ece2b5858ea04b199c0a49024a75f4ebc0ee53b182b612929d7c02d01e14eb61aa8f4ea75703c401681dea2230534888450f89da143c29b53a984fe48e2348c6910d7d4e9e22b930aa7474e8c74553a5a6ce1d729d1d3690eb94e860b1939f86aa04ec9b7844503394df608a937ca07f40dc3aa903ea14b118c85284b8a73b3a348b8536b9d164dac3ae539b863a07729ccc0031cbe49d28a4c29d22914e5e7489156a72b0cfc18c835ea727103474d53918d3e139c361538f834e455a9c6c26904da07729c5c26f04d203ba9c4c00324e906160c29280a70f000c81d42078086044c06480ea8403081c10082a6846708cc11a86c8a70b0b3c10d5383883217e29c0c14f02654dfe21184b8a6fb09ec57a50638002418a9bdc239158d4de60b3936ea6ef0574250466d8ee2163c3f7866ca6eb3a2c3ae86cd26e715c482653719f923c728b4c40d08ba04f48b443b988ba050c1dc51a1874a1f348d0839686870d0c12453398aea4ce2918c27f24614dbe09d8f54a6db09147fd4f0387d23c0a9b5c04126d3142c9b3c7b50ae24d8c7375365807607ec28591b0a6c71b3438991b104a64132243c45d090d4d860d287870919473e2b585d3239d4d7e3898eeb25c14b4e7c3814d08e2471c96990daa6bb087413f81590651121e09e84869c9f09140be8e4e9e7f15c479f535ba5be4d663c29272840b08142a08564a51b087494641e18406078279fcf3f26814d5e23884a483eb15040fa534584724d1279fcf3f20994d5609d82d323ca3f0413353538f6a164225cc16708c612e2785d2730cce3c2a9a8c7af0e514d3e09d83b8a69b0d5409d82d304ba3f14393534b8196053c57a518188ae137c8c0534982b6129a9a2cba31e7e44ba49cc47712714d06285858ca677451c1e65339847216e299bc33f06bd4c4e0a68868a623052426f92730f0e3d52889c145034105d6238817483ab11c488941cd83aa0732851c26904da077a7cdc27b03b13e1602a90a31f0939261d08e489aff02647cd8d7ea2b724e40b05125807e050492e910188ba0504244506f82ee393c01081349e0718c4319807107313b5e09b81451afe3c6c7094be19b7a052c6ea4bdb87fa10725ebc0a11d960dd25e9c45d08ae31225d1c1a922012e660a3906e9703058c25e4b7b8b3a0f1c24f4b0b87a647ca568c4630e751b1e22b85752249099e231816702490996134826b06510986137826b026507068ad826716e6099c99c915b04c60994130803f266e02745c086e7043e1c4c3668b7b2626070410c821304a613fc2b482510b3a0c6c18f8ad084cf099c01f809d0dc61d6499d8569214e4212133c03f013a1b8c3ac86e70e96099c5f080c123262c749888b1084cf00fc1b1826504ce4ce404e86df0d8e01543728f310eee1b9c366871307c6098c10f8bd31dae4cec73b821307620edc2b48231018202ec0b18ba317ae05dc5cc8f0316152f5e11893411e062f6c5eb84df268a173a9a0c14716322ccc98984df04a206825d1cba31e062c425e9c03f013a1b9c3898bd31e064d029a3c40d1d9d4d1634984baa66f00fc99b52d181424b4417f4b9997a63b5c5cc5339a67213fc7e153438196053c027827f01e14d060608b2aa67f11ec8494edb9db60de299ec1771e394cee13182651cd700fc735533984c6099401f859f0ad239aa0bac0951e3a05440ba4be1807e2f845dd9337a6224b4404e5335803a00c40eb5333877e168a998c633020a0a9a8dcc63123714cbe0a390d48853) (ReplayFast.packedGroup 6 0x386c1d090490a7e548c4cf50dda1ba247c70250dd99c2437469d90111b02059409c803f23de398c36f8e0d1cc2463c63991e31c3645761ed915ca31f40446c08ce121ba34ec09c9470a1bb40446c0813921ba3814060841700a231cc9318037221e383286ec3e32022360409c803f23de1b8c77580c118e63f44a8f8e0c9f1f3e3c3785011a31e34ec48f8e05017e338401f95251c1a36e40608c7300ba3e7436a875721ba40428c7d5251c1a247c7028471014e549c63980c319c200fc78e80cb02a245140b1818722de463c1035527aa4a51b448f8e051b7200ec08892731de554960ea8471012e0dac1ee83cd0cb20b841a28f1caa470e4ca90ce5d20e9547e1d0931c8987130c83a551d8d2612da9cdd39b03b5546e2fb8f28aa330a642fb842eaa2f339c0308c9ea0db00fc8368378a5a7105c96954bda97a1bba7fcc6ed1ff1545603c80c4aa2711c40a884a0a2772e640a3913b0f1e00049c0c6e9237d4c3e23d9380a0bb171c82e930a861f0c3c987438389fe0e0aa88c383262e166c25251a3846e468aa87c0111ced54361d183f68263456c098530788ee025c1b59306aa17396c10d4e678446399aa84c46b09ca19e604991c702b619e29bbc4e526ed3e9e2b585d31f4d541e0bb84d4a8cb464c01d805728c95416111868523b5540e2749212aa033cc47e954ff89ca11ac34794fd82ba128aa7dc0bf044919e633c84a282a7054c95354f982ca45ba924c09f0dce1b943da8e8d0a6314c42c8430f82ba032c18781d4a0bf0f64211905f24651cd6139873503fd09de15682768403032c9be80970bd653dc4d0804500ce49240718113054e08040d781dd0066187c7a1524981962684863934b083a0ffc92445eb8bba17aaa7bc5f70bca1072a7ac52f26290aa602782a89da711ac82a8ed30ea53e0602b816520a6000c77946ff8dfe1c947c0476b8df21c74a3d876a87d301c41f48396a9e7001473b54f184da09a402781dca56b0254136826f06d64ad2a77c57b23ad53b6290839d07013cb6796825a8647087c19154eb827241fa24ac6a70d7910262048770825712540958160a9d31a142ce54e780a6087ca734fb7843e148c7db4f3f846e3cfaa6fc28b053209a413794dea6e7028c4d3498d9cb64dca4acc959032206245054959931a06344ac54e1967207ec5ec51a7a34e3e32739ce732361466620b94e084c30a5414c826b04de04b48cc8260a33b467436f54e784da09a429781dea9cb197c24454e388c649daa70c15b20b1283e50782f313f553760ab94dca9bf045c07454dd88e20982a6dc0eb057e03c2a6cc51f215150aea158c70a9ab04e4a6a54d7828a04e46bd452b8a560202a6ace5f224e003c881501f9cbe51f480f538181960b749c054ab829252aaa69c6c50d8218ec35182a6a9a3067c94e87770e01533e3728e8d09c61232a66ce8f09194dc69b88c14a9970b3c8ad50898a3e4222a64c0cb02c1531e09c8d88a98b0ef425254c3806e43c6878809ca98300c48b583cca97f1b8ca5eceeb241d52ee3669156a35f11dc0bb91aea9731a0c5bd54b78d061692a5ac16724ed52ce23b8177025d52c60bb8938a95f032c9c054ad86ca115c3b6c76d215952ae333848ca95313cc2c254a788ae49daa52d0bf28c512f621184bca94700f405054a190f606e4447549f81fa10caa42c30902653f0622b91fc8247108c0b384b908c604ec3c987950df21d94a42812282433f04090549d884642926cdc1471b354bce09c8d9c8d1303e485b46798cf21a242cc92f2a937108c1c34ed7828e3b5aa4ccadf1326111c57554158d1e5052a4bc4c3085d1a3634394148cfb19f434654958bc216124e9c9d5134a12b44e95479a8f2347c0a28d38a927104c06680eaa75709fc9d54ec19d82051c09c8c46a757013c9d554918242049400683b704315026a048d83028a35aaa47d1990265523618e80eea4eb0f54779518f880e463a7a2c1651e8a49d2a45d48b028a052c6e9548b9b76051c70a53ab86ee0dd427f8407275552261858134a90f1174245530980d60e8c9845485800e171aa41d1ed03de0a9a7ffc5791ffd520696c84a2a8ff05047a4547d85a651ee1d783b11f0151e60a3814b1a3151de1678938a8eb1d841c35473878e1292a12c575284951c601f946f9f3e026a96cc13725b13eae2728faa9b3704e46cd546d87aa0f64706546b9ba605046b554699fda464aa33c16524e90c3e18780f0a8cb1d7c36e8f9ca8c71a3c2d145eb8bd61072760cec118ad518634785a4a8bf05ac8b7545d8682173aa2dc43724654fe69fc8376a1bb101c86e5459829e405aa2bc6310c5a1592a2ac163029e514e22a9016a84b00fca1241d784d209b40eb545182c645baa27c4072215513673485af2411512e0a2814718e1512627586c0a88f13a46e854458742510e1ee931ca1b33c740ea90d926ad4fee13493faa8830444779543f961650f63b086de83eb01bc0fa543b85a647d40068120a8734c148d846918bba179c3178690a86f11f41e6507b8d8e052c83d53f18d8e4fc2a1ac65f17ad4f669ec9192a84f509c2c6543387b21ceaa18d0570e3d3bce02b8ef2a85f18bc2e5542d805a006c07850d187424342a15c45718e5430e27f90c2a85318b431786c2a84f00fc8d6542587b6508e120899d933a0272a10d33f0269468e04e86e70dbe)) (q (ReplayFast.packedGroup 6 0xd7aaa4c2bf067a0d7aaa3c33f030520e619e81ef27f520ae4158838873301d41f38398905b54d4a9f482b9056110c4165537828a04fc6b15409a81254daaa2c13d1a11508e1ed856b2845550e316862f0d7955062918566880b101432e85f8aa7f18bc1a093faaa7b0cf431881f127f554eea47817eaa73022c7265537997204ec664548fa91e04b2a9ac1ed03e64bfaa99c2bf06760d7a924c667249154c619d82e0aa5f0e3c79452ff81be4bfaa96d3012a5742bc2e34f9f806e3e7aa94c16b09be115c82f55278b060f329c0d3810f1d53662748f729f5311747d49100a95b106c54c549d88d6056c20b84e70941438e01d9042a12b00fc84a90e2a8b70f549198ec7083e0f1c82a545188e2451aa1bc03f028e4532860c03b21823c62a03d1c1028e3da2866c71d219a08e40089156a73305ac8ae466f839e19ba27ac4f500654d6689482df085a100409a50fb88d61a0c92b84a3080e43ea986c50b20d94ba61b186c69d0f02541f78e86a287180c8a591430fb5070e01c807a837b070c00281bca59b118c0b3905ca0cb403c8328e8a82470f4409152c7a15a3722959c3d1293949a627a81b48a633cac3d78530a4770b4c6b152098fae0b4c6b551c387a252b28c1c5570d7917be2ef85ef0a6545de01881b50bea17bc27d9436a2bf17d42f0841ca28f0dac1ee83cc87230b7c0198391020e10ca8a2c079022d399e0ac8e66a2670a6c146820ea22b4b1c9044715a3621c5473750f98f6239c237fc6ff0f1d1c1e09e90f902ca000c0cf870721ad443623b91c3222205e40a99182a17b08842979079082a106c85e5073807641ca87dc1371da9436e23b893928b23e8a84ec05106d20f7c1d4931506fe187c8bb841521f540f61cd909c9f1304f47ba4f3387b2051c8af451980a214641c04ef582723d2436f92449d9b059c09c8eb524893af697c86ef0eca42b2753c4571c0a4d621bdc3bd06f5385601b90429c1f1394703c3df07ed2ad67f786d48ce340f436f466f857a4bb22ebc66f0bae19c2557c269057a0a9a553c33f030d224e1f183f690ef180c75e914a90af224c42b825310ed28ee51d8aa7146e12d455a4a3b955e28d42558a3a955f12b42578aae873f0a3c15081168407011c1cf806b012107d610181f49bcb0d94a034dbb87b63cca307c0cb228909de3078276901b18545ed42b7856e20321fdc0f907f5130e08284c28203040488a4d8382ba4aca69ec3ad2639338e235930c98eb025c88642d584c60b521bdc36906f52f961e391468faf1f5c7038de51b761f5c7038ecd1df238542718ce3009a0dfc6c18e0f07ba2f9463a84071d4e07ec04086d90efe113420f83952486015416b8d3c9b072f9463a87d71c0e360c01c8de58a5237926c1cbe518ea01746dd8ce31f3a410c369837d1cc23bd46c1913324d13bd667192e908ee470ca288d3c9d9b1f5c1d38e0699c71f5c703852919c53a9e5f28c75022236ea671cea709fe338c5f28c751bca07ec77a4e5783f600dc8ea8e570dc600249664ea78fae22947034be597ca48ea5f3c4e324a52f963eb8e070a52379401e8be717ca030469e804707520dfc2038dbb1d4e028437386cd1df238542719253076e08dc82647d79f12383c86d8ce306c61f5ca048ecd081a511470a4f89a1b6338c6dd87d7281247bc3718eeb1b0600fc7318fd11a7a030463a47d7a1b6338c9cc813729163e2423881d5228a1f5c86d8ce3273213aca455399a1b6338c1b18ecd080e103470a926f89d6544a86dd0db018631d28e9c16509c6103422e8f7d23f64e643c250dba1b638546dd946524d1436e0618c751b7600ec08891d3080e436c0ad80bf1b0634f40b28ef307b23eac1be51d3a3a649a605f8d3ca3a700ec6dd9073a0e6435a8d0c0cb228a08027cfcf9f2381461620a8fe2a2bf457c75c86df23a544b634d85c89d4f011c09b83691f125024a45912d1d4e404c20b81d5012e4df4078834500ce07328a8c007241d40f63b0945a9f13032ca044ec780c21a7c1f585cf0b9208c429a8ec69c371a7c82a83eb206902c611b83d902de40248a886ed001602c270cc4e906f9384e03591a09c1b15ac1eb93189c0b0d948c24de393aa0fd44e74db9807249ba6c0c221238d34ee28994d899c315ac81e8e7098e708842cf437d86fa33840618c731b72386c7c48de30a5238146c08e13017e49ac69d4db986fa338470c837d19c236e405f8d3a9b733e246f185291c0a36e47068d811c2649a43f64db99f12378c2948e051b02384c1d0928b1a7651946dc54cf9d6e091a7c4c37d19c2030c639803903f602fc69d80571f1236e2935d00124d34f1c3764e19818631ca1bec37d1c1a549c63980371b02384c9358db886fb549c639837d03f6378c29494cf1c090df6a678e0507420f741be8e1b1e4a14fc00a952306fd0df6a678e0529da38642948de323aa1b7c73086e70e5a1ed41d0952718e6174c738900104b613fc69d823106fa490c9348ffaa9db0144a7652118ad64842a93d4cf1c0a0ea47f884ff0a520eac6f18e192a4b475401e93670dcd533e7678d81081a384aa5ec3bf0b3951b62068147299e48128c7c3a7242536066c08db8a1bb105c808c05124c5401e1d092129b0340446c090dd018602fc6398d3b00ae059448f8e05231e52f4803518fa1ba056c06180bf1a7601241e783db28da) (q (ReplayFast.packedGroup 6 0xe326b0cd05187a00ec6b58cab172e359404e86e30eb20ddc27f8eeb1d9e101c02e80731abe359ca098d609acf35ac6558d05187a00ec04e8b971aca1b8c3ac837709fe3bac36f87610dce1d2c8468ecf080e01740398d5f1c86359c98190ad076235a49e78fab221609c409b865f060a095c7824e43a05a32aa6b6c667232610349014d6b9ad62e5c6b287ed0dda1bbc3ab8eeb0eca341461e8b971aca0f5401d930306e9341606180731abe32ac6828d638a52358a682c03f013a1b7c7308b971aca03043f68d04972f01cc6af8b9723c635b429480c10186358c7718d04972f390c5cb8d6b817e34125cbcb971ad601cc6af85291ac6390c1d0804b187a3adc6b6853f2092484c1ee941709d2359ca91840d153a028c4cf4eb78ba615ac80080bd07b608fc37686f303ee1ebc3df8e710b7213fc29a8562972f01cc6af83a1172e35b47218221017e341411f824b14dd390e0398d5f0a52390c6b14b97874249e45cad28b018901ce0398d6b172e35b42bd83e1172a359480583a10a7e0e5c9458eb700ea091a5cacb971ada0f840398d6b0af62e541d580c30182358c6558d0500823d1e8599214972b01cc6b58b9518792e5e5cb81fb187a3d1c0608d049e8f01cc6b58b9703f63d1c61e4f2d9e5a4ae25cbc0731ad62e5c61e80c11a0a3d1e1d58d6301863b8ea128caa972f01cc6b58039172e3594a768d631c8602fc6828edb80ae3b74375914e9c870f741d08cab1d9e103498e8d66972f01cc6b58b95972a32ac84790911ac51e7638e92b881a714fca9140bd8ba64aaa039c79d195601cc6b18e8501a501ce0398d65017a30f43ce8cab172b01740fd8039017e01fc16b8d04817b1e746558b95017a34125cac07301be3592039c79d195601cc069c0c3187901ce3ce8cab073a3a64994809303f601cc6b685d3017e4aac6824073873a0da45cb8b951e4a034c82483e700e60f341fe8fe308ea10ba3cec03d1c8630f478c81fb0dc63bac76d8d6d1d0a01fc7ea8d6300aa1e746b24edb9c8630f478c8e538dce393636692b89c8739347218d6c9c9b478c6b280c101be3412721c03d1c86358c023838109fe5012721c03d235a44ba6cdc36327e10e061d3838094ab53cc04e4a2f807e050422e91fa945b1ba49144a2b8cce497a514c27f009e4eba513cfe125a9289623a84ce9447041c9124a21800a02821c1c4070705286e07580ef04fe058250cc3dd2a1928562b591c28933126420e4497892e1072509c57507a61dd24f8c4e3133127be2b583db0ee927b6206930c93d309ac137847724a1279e34f8f4693c71e643e149e1806e3c3a4e2ce431e31270e26f929c912f3c6472c8e708f4f08fc1ed92ac8f2313b43d387910a2122260b28a3c910b06dc1134877855e21da416ce6f1dca1f7a413c39b1d3115969a8825a862f139423594fc85031c7482640df846e26343f640d38f3a00541ce90490b060dfc1c083fd1fc5023e726808f04fe023c06f80d3104e1884189831701c60a042b288851112110c44b428186de0f141404565857e555404580df01a6023c18b86bd105a15924dfc03f1db520e632e8f42878311dca57428186d2168429940df811e1acc1ad80d3057e045c0458089010a0a042b240d3811e034c06f88270aae18b418982bf0ab20d6c35883c1154220e41298a549073220c41c8a6e8c8f191c6744839867a20e48f64857814a0312419c23725b9209e4139539057e55542b3482b9b3651aa413ce4d2a72023c1ad86b1011202141408562903b52bc987909287830f0442b4281811e0a0406980df06260c1c18b82690c6254f49fd81ed103a0f2c32e8f4310ae54d21e5c3cb253d20761e483c300651ff62b38e530abd191ea638dc0811f0afc047829b06bd10161ef84d4802f20cc00b8032865b209c4148032811f023c35b808f0d72036c0698fe5057e4bb408b80e3057e022c04280891056159c8b0881d0399023e196953f011e1af2196c08f057e555caa5829f2a7e54cc07192d50392045c0428ee30809023e15f955722c2036c7f2954b067e0cb4aa4953f2a66038c35d8647011e27844d389f113da279c4f5860b138626ec36787d90fea4b9c8ef84a9096a16b44f189e9293e0e3c2b3408f857e038c19691610c8e1ff45128a191442554c4e289bf039e44cc0478a128ffb0afc071832d22c2191c30287fd144e28ac4e289c31381271636787d90fea08e48ef47fd857e038c19691610c8e1ff44e182531389270e0e7808922651ff62c585b11dee1f1e3fe87c70ba9191e5038a2f13de286c5118a29145a191c30585b10d2e1fec3ee86cf1386045c0478a14aaaf3f9406d9549138e0afc4eb8253137255560448116aaa718043038a2ca98b1aec2b3523d844e02927f2d54b067e54cc09b8869057e038ca9f95491fca1ae4a6286bb2a96554c8b0923f2a7248f2aa9c13701be0292a62c1370e6e51cca6285cf2aa64214aa8d1610b413f9609b954b067e5524a9f953301c621a4aa88737094e472c7f286830b9e554e11594092aa655547fe8cbb028a35b2aaac13b027e3ff466555539ffa36146de813919c93ff62e98ffca81350243eb52ff836217e2202c28301a6037c13492ff0ae60f0c1e292cb0809553eaa9954f1b8204ec6c455539c0635ec09e8db2aaa30afc0618116aa9f05240a18d62aa9b002481b554b857e) (ReplayFast.packedGroup 6 0x1a5647c88610d2a23ec35d825711ad1a5647c886107860db4017836b2ace235c35c86b311fa23fc15b87d90fea3bdc450833d09d210b4478888325ce210c05b869503020d7c9ca9484a5cf0ce425a92e6aacf218412b88f88c031894300849711d912661b4836d0c3e1262ab2c2690c3a17e2aabd5571219558eaaf9535100d556e46d843711b154362e888d0a597202448692cb2a19555e493843712315436221950c91d3236c25588e890eb552443a4fcd803a00bc7e645b385260a7c1af449786d20db424b45af8b6616bc4a445b38b6216cc49e553b867e03e4a9d5549aa9212bc41e5551924610f448a5549895212acaad886490a712a425784ab10a6556c48d462386d20db4311841c8c43243c2c5890a83a7074c31048d5878a55442ce4815902a2352a39c933037223042c588c4926721cc2c5886e920b24142c58933111a22f2482c8c1111a251200bc031003a009401780170b1620da310c36f06d21882480c88105f221ea40ad54928e5202e316862f0d7d07a61b7836b03d120264868809088e111449348099016504c40a480792022024aab880692032404aab843f12092406488844512015586ab095591222112448c55619016205421e8808aabf0f0c1b683bb06d610b4aaecf29020a1352a1cd43910f5556e1b6836b020a10d2461c6090bfa230aaacc441087e249aaabc43b086e202a19bc5b3066d22e64938877117154ce44d95331129555647d88c9116a554e1798876aa9712b448e45af8b5e250a453c5ad114d552617c82ef116154fe6628667197d407e0a1901e90730d0441c54138886504a967c139259d468e2bf91a29abf0db46af4a1386ca284a9bfc3d126fd4dde2359376a9b30f7ca6c553d807e0dda0fac24303e9499e1d49266899310042644b9787ce2e5aa69d42929a53b1e1ea8ec6a9a3137ca68501f9d22407a7ddd4571f75474e09e91d28d2318b4348446187ae118208cc11900e55286a50885882df05bc0394839878a0f0c14f833b10711cd60f182eb0e6954d630d836906da1072310c6210a65184e30985328cdf00c400e86190cdd517619e945caa67162c44755278e161dd2a86c4391221541e018801d0a46077224bc61b092d531e11b8d42a95f18bc3258f42a78708e49e154a590de06e4460549787aa396aa1dc6f90e3a50eaa34c2d32921417e231905e905f00eca348fd0905320bc1fa8828a91b48a43718eeb007e3f42a26c45d1c09500675f859ca12b39843b0944c918f018484a48b389b64a820f4c1e90a9119be30e81dc85e3231c412940105e219bc459547391660bcc463546b91020bac43d543990fe0bcc44d48d591ce231417588d4921b2414486941386da0dac224843d100e49044805405884613744884a2f881a28baa00c825118e0bd447352cf801a002472f8e61259d07461f6809508ea549a0e4c1c903a200ca0e6c03309ea07340da5141a2c633c2507d1410899281e50782eb05f2281a9f8d0e91ea9048e2708122a7df127c07384a2a79f03b49f780e8a59f05949675307885e4c1c79453c3846e352227ac36f09e94ef607e952e9d2f0f6422b90448f4f174c3d3823f00023a5a3d4c39d209118de04484d6850f13b43d48771050e18da34ac28d051e02dc896824f0952169c34a4aa5867a3d024bcc979088a112455253af88ee0fb4a83521f87fe1072139c5d7243e09ca7e7c105292d166e2cd8fcea677127474f530d863e19ba97fc2bb06260d7a87fc46b09453b9e87f80ba855b0ab477352db8232063403947358c1a06e439a47e38fc618923fbc7f7266d4b562e481f10b9d4ab62bd85c89f27104c20c8f92a34719cc2ce4e9386aa05147494e5b846e468c3efc571000a000410a8e5b0fbd4aae1ef83dd1c3d4a7e02091b0a53350e495c49c985e62722933c04706fd02c623180b0a3db0f0c8f6478b881a1e2a928c5711e1d2c3637391d481ef04dc0398ec1028a310458680f7123e3f0c62140f7923e310c97e80f6a44b069c9de4f25843e529207bc4ff04fe013c91880f1145203dc26b4b0d9882247c6218b0f161a30fc9288f250a16312c347859d1a0b3414a394f25923e4894621499f9e4a412400a899ea4a330fc62184ff244b00fc1bb94010ebd48568098d610a39129623791eb094919ee33d868b20f214bc20a92ff05510cae13f821f0655480e730856b0e76002c8a751ed879216727e3cfc72675470e3198631072546f68a4842ea35b0f741d083f6a26f15149e151338d0a1692896c291051a061a69dd48d01d50f2623683c9077a34ea769c46b09ce3b4c24f42a9843e0aa287dc159254d430e1e2836f06da0eec293854d225a17e2849c6730cfe3d0a805c6bf0a9617224ecd13313b13f960fd80391db53f8601f868f21861672264c4c924cd07960f285b30c6d3d1e22b94329dc711dc0974eb7848244da721c40725b535ae73887ad0f6e3984374914f000202726b4c15108e23c7430781869acf01ac1d28090817b07ec05e4d658586079c1074d6382ae46f26b0c0cd1ac12ee65bc8f0317713586027815d04fe104c0784d5f87be11cc1e64d05878e438488e4cab89ce43ea61ec03f1e8d2e5e03a8547072d143e11c929880e701cc6af8d63172e35946828c3d00ba01cc01d8d6b19563b3c846809d03f21b7c37187611dd61d6403e83770c16358421d8fd90a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x202c1b6836b065a10b479482991e861a74412c4e90d810cb640a832d0f86005c472858b11c10cb641287c303ce0cb2412c7c3102a203c12b8917087e023c1fa8924902b079c00b88248fbb094445547c3910617123ccc90b04ae23622e2c1e7002e126e15b808e85db005c0f38814856f0fd436241df803a00bc40980e8802f079c4298695011e227c35e834105da101c1e1801d077600bc1b588131142177c30f88b101d23f34993808b073e3dac268812f0d4e077c7678f4106120adc00b82bd0b16249446892db10a10ade17483c3005e04bc00e80e90216128c1e2859d0d7a0adc107935d199233ec67f84df11710ade2d388c30062007401283bb06d607742e2849b017622d442385d50f8a1f0c3ee8799056e19ac32088d2916b36bc6f98df718d235dc69892171f01077e018801d004a0eec0ef82af10ae171405d48b1878a079c17688a10c3e167434a8813011e227c35e8341080e04dc76a88a32a66007401888a303be22c41ae815919ae528444c888b011a083c224839f0ffd22c61b58f41107222b6768956091470c6492548a183ce0bb434a889f0d7a0d0431783c306d20db41b5841d0946057406e88611e861a742169560913f1a5417681e7078a0f0c1b4836d0c5a18543588625083a128c0ae815110c23d747a148538d2a0bb40f383c5078600c400e83bb1252227c4a58947011e15442ae86b110262504439955f129a133c2e48557118a077442985ad126e06e46fe489f83ce1a54494836d06d6228448d9241113d228634a81e7087a24a244fc449102d13361b6836b099a10b2409c3c30c47039c2518622849b007401792ff0499203e409858b101d0bb61768881811e21d61fa85d085db1ac434a82ec862b007401780ef062a3d4a176c2ed011d20e61488f6c9013155c2ce42ed85da079c35e88092abe201a18ac01d005e0c52404c62d078a0f0c00e802f2a720a6431c8f430cba0c1c18580f085db0bb430bc08b1edd0bb60f386bd058e0074017938b01de185c41c835e83cf079c04783f505da186c2e8c36d06d64b2c4868809124e10dc920891885db079c04783f506da0dac17686c3295e0a641458f29075a045cab04361aac20374965955685db079c15ac08f075a0fd4356955f2ac254e491f85d11e81079e35b86a903ce18b41b7836d07761ad4343867711020fda0f3c6b507760fdc35483c32abe133c15a855d03ce0bb41be886711d221d41b082571291219e49288dd04ae219a1b0d54911d212ac12b891685db21c41dd83f70aba54d4aaf87c706c2192c176825710b9192eaad88dc86c3239417688d083cf1ad41dd83f70aba0ad41e1864b0d52557c267855710e200c41b081e7144d0d86325865f06c200c400e836b03ba208ca5088550fae377c1be8de10ae20f44206845709ba46ea15ac64b0d6a0eec1fb855710e218b400e867510b60ad42ae938d113e208ca5088551795227e35a83bb07ee155c33a885b003a0a2c2ae938d075a0a640178117216d220e2ab808e8c97192c34ac3f5011d192e34a864b0c5e0ad41b7836d0d5a1a0c33f868521263aaca9a888310aa227c14c801d0c6e4e2a44fd507044a028c82c48838d061a5431786a90d0a424ca9a8be3081a243234ac6730d2a216c1dd83f70d0622061d6828b0532045cab146958d861a1434a888110c2424a440c5b30d8521c6135865110b5207e0db884b25de528240cc8371032094c40f486185160d7a42dc62d0c223d0a42ad46b10fd212e1b7836927f9208e190924a9043208c41082ed1161208e17b82eb104519be3378226908f5294498484587860eec34e84ce9087219c43284ad107920964a388e704ae21ca402c5232345200612b88808f8f20644128257106d1e86169887e8d2b0a7c14a90928c4b0a5441c461984a6095c44f460184a621e22e8c36f06da0a6415286768b370b4c8c844b5847e00fc85c44af895e24acaa58854895f12bc42384ab108912be25784b51221154e45188ad0892200224dc87110ee216a21cc3c30776557c267432d926621aa15ec92110964b6c46642b586de0db4ab242af81124a92156c36906da4f5213ac28f057a3eea0f4d1731d3a4d020f3c31d2495079630c94ae811f023c1dd83f6811f1a542a988fb03ce079415a82b9055e235c40288b501c6023c47680fd087223c20f2c8fb11f223fc0f288d70d720b0c47e85fd0c4a1f643fa8ef711420cf41af888325fe0c24aaa41e591f60dbc1b683510d7e18043ec87db0f4a1ccc13a82e9055a2324135865103ca22d430e85f9053e1e820f2c2ad1192194417488ff078a00c400e8025077600bc17b832d1106126c2e8859b0b9e228447981e903ca23d2156c2eb116a4c34441427591064c3445a860304e9079e34a855311f61aac35988fd11ae17f415a86250fb61ccc0f382bd059222d440282f90559079e34a88610112154c47c86b311ae210c8ee8523041e079c3e351dd8aa623ec35588fd0d66235c2fe82b50c4a1f6c39988431106074c8ee88b490c3154c35988d710c223b4421855311f61aac47e85fd0d66235c15a86250fb61e641b7836d0c3e3aac464864105de19ac2c3888303a65552430c805088e23ea421c8f906de0dac2af8e4b0f8f095445045538aa61abc47f45538aa61ad447e45538d2a154c47c88f50b5a156435d88f311ae162c19987c723bd) (ReplayFast.packedGroup 6 0x5c1e1836906d6388463f805d062a33b40f2927125360e341e88e2f083e4154715431586d20dac00b8e21017e44546a341e5a87a3c620ebc08f002e0da4018801d06d624f42aa854d0b89074e13485ff0d89073e13483c30ba20c7c311408d839e023404783f5102617420e7c08d04d214d40e7868521260a4c976852303ca1fe20e7c08d04d21874a5781cf0a6a005c1e283690776172471781d703a60796986856083af22542d6889c811b073c00b836f06d20db40eb81e5062a2fdc5fc808d0cee028c0a687d71b1a3a943d0431583ca1a543418685055a424c178c5b328510ab61b4880e83cb075c0f280a3011a0f142ce808f003a00bc28f82ad01de0fd436283190c4a3d02156c3c50b3a12641e2859d0a46028c3628319044902360eb8137039e14d4047801706d200740178bf717f233b4046856105e231fc04580ef0c3e12641568f43065a5582178c535039e0da400b81d7026e02342b0836b1c422fe45fb808f06de0074017805d006e405436f86e30ec23bac03e810b01de187c29990c31c5e2c2c1fa9558811b0da41b580171c42023c0fb808d18fe017401b8eed202907960e78017113221ec44d860303ca452c43b87e10fb60ba448094390f461ccc94081b705e23b0c44742f186d217bca9841e5878a16820ebc1cf011e005c1e18369003a00bc07880e907ea022c0eb8bf717f20c7c25186c51c4e3dac6e2812f09c6363409e882883af0f0c1b4836d03ae4c7c20e41d7878a186c30f859c839f073c2c381d7128a22540e988c103ca212c43b894711820ba417e8e47106d07962c381cf03ae251444a81d303ca21bc0f188c122961f643fa87a509fe06dc293888d05e2197c2c987b70e5e0c54472861905d6543218ac53506a21ab412e89490b5e0cdc2ec853685e32304047836f06da251c17988d11d5609361fa86bc83cb156c04741d7839e023c2ad81cf0a6a023c00b83c506d20eec12681d703ca1724178869d07ea154c5fd836083cb005c1b4836d06d60794356829917d6174c7948bfb0d3e2fcc211885285e3023c1fa86c3056f557c18d833d1e8255820ebc1cf0b0e0934047889903ae079444e85ad07ea154c445831f282509360e78587011e0dbc1b4824d0a66187c43a424d839e023c1268899266a0fd444588132825093604783c307ea1af43628341056e0c6425182ad04990ade04783f50d7a1b141a0836b1e8220e44568314839f14d415b82f10ac254cc2c382272a66073ca998587011e007401783f50d7a1b141a088a31e8203a2178c2f1056e161c29a89451262225427685110ac117fe30e94af0d8514462ff8017261a23048a587e10f46221428842f18ba614d415b82f1011e154c1fa83618ba20c7e1b4836d0c36192c20e42f1811e005c1e28369003a0db41dd836b04d209ac14c828b052e2fec5ee856107ea0eb42e4820f1e521ab4851836110420bc215bc08f06de0da41b682b70d0e0c7c2e985530cee0fd4407d4f70ba1154e00b83c506d20eec90d8bfc863f0ba44a28895063e203a15bc535056e06dca998561011e02342c38017078a0da41dd849b0586359410785cd054208a434a80bf0c6e4f0c2a9480f90ee230215bc2e9011e54cc4078313056d203e482894b111a2312401c01706de0da41b68bcd1bba2f3c33b47f9878a167a0ebc36f06d200742f281d70a651f7600b868506d22f745ef90928f874ae46d346198c321f74472479987862154051915a8d3b16bc45585af114e22ba325c6751e8517160ee88471bcd13368729218865b0db41dd836b085a3ca4082869d1e450bb6407881683cf38842118e2a802f1a5417681e7002e023c2ae86c485db005c34a836b06da0bb492088510c96133443382570f3210dc48b42ed802e079c34a86c1011e133419685c50c720f143e1859d101600741b6836b075a0bb49c694e085db3d0c34e842d100e0dbc0f380170b8a18e41b686950d823aac19683c50f86167440583c306d200ac1dd841d27de360c17687d6899b1a540f388730f8621ac3028803107a005c42f886f065a171431c83c50b3a0f0c1b7836906da023c36085511d561334436885d10ca18a427682630c820bbc3eb87f90fde1dc41fc886329fa1072401c32d03ce005c2e28639078a1f0c2ce880b07860dbc1b4836d00560eec1b58163102a1a543608eab114210b440188b110e62174421886305de303c20e8d830fad200e4418695102a005c46c88dd10a210fc40148b19106228434a8815065a079c00b85c50c720f143e1859d07860da41b6879910ce3b3c20e84ad0946056c67f4883802e0db41b588831143005c0f386950d82058c2e2863910160f0c1b683bb06d6134444fc69d1e520a647a14815902a227c2e286af06da0dac45084e908592286208840b081a0cb42e287c303ce245c48d8913123a189c31f808f0cd215443f789150b5a0a1a44fc815080e0cb40f380170b8a18e41e287c30b3a202c1e1836d06d61b0424f840d180e3d0c34e8883885a245c429c8db04ae219240ac40d080e058c34a841f065a079c1e287c30b3a0f0c1dd836b093e134471984231c750cb60f3836d06d60cb4920885110a6188404783f5102a162c48b84371249214e196885106d60db492086950f8624244898437124121460f385c50c720f0c1b4836d083a037434a84a2865b079c00b85c50c72)) (q (ReplayFast.packedGroup 6 0x44b4344818680634c6c86c402f85a601ca015c01703da07cc0194025802e0d2ca41401d86ca115c7f3401781b600742fd808f004a155c1e1836906da00c420e8017005e0fd49f74017803a17ec04780250056155ca99808d0c5a005c1e283c306d20eec30286090cca24c449d88bd04d23d0c2a8865d0b9224b418685ad1c11023600e85fb011e00942ab83c306d20db435786a9006210749f7802f0c0a182445e4031803a00c449b860b121d00c600e8607011900be00e89370c1a2312015c017004a00c4357802b01b6023c1e28369005e00742fd81ce8063023c1fa8030811b181448440318056036c012808f002e0f141b48439005f2024715402b81b600bc1e2859d06d20dac00b8e21095200741b6842d084600ac48d402f811e155c012402b8c0a244a00ec08f07ea00c406d8025011e005c1e283690aae18e42ce81d3039e007401581b91c5600bc06d808d087e10dc17680e30c42075a0dcc3c5004a023c06d85570b3a005c1b4836b0372108c710808d09c236fa0dcc017004a18e4316808f0aae074c0e7801d1e8618f42a880db122e246c4888913122a13742c584ed0cd214343a787ee803b00c400b8369003a0dac1348beb271a2fcc5e684230371073e0e980250c5a005c1e1836920aa21147a181cf17f5074e012862d06da0dac216889f2abd00c6012855d011d00ae06d80250c5a023c00b83c506d200c400e836b0aae18e42ce81dd1e8621140158ded1bce37ac211802f922e246c2c589128057009431686391e862114018801d011e155c0ee83c501b616741e1836906da00ac1dd802f294206e40ed841d03a603a40ad8d83045906e645b8913037221920edc3c501b6167400b836906d6075ca3981e683af248421b890883a7036c1e1836906da107406e84a2839f036c012808f002e0f141b48031003a09a42ae855703ba16745e68bf70ba6211a06dc025011e005c1e2836907761aa435a84392abe15442e480db052a0a5c5fd8bf30d3a12bc05b824e81b7009404785510aba005c35a86a92abe10e443886b70c5a0f0c1b7836906da00bc42d8677063e19d440381cf0d3a0fec25781351c4a362c1be81430f8e036c3cc41cf802e00941e286a90776023c2a885c90d6a557c21c836906d638a471194051c59023649289290b162482012c025039e126a012c1cf004a02343ee81d311c6075c134826b117e0bac46741d7811a074c34a8923004a005c33f83c306d20eec84994af0c663c544a1891509562fd20e9c0250d06023c318909307ea0ab20e7c2b5004a0f140e7859d03a600942c3808d011e0dbc1b6851f0a9a3aac49f8941117e233c32082f32285074e15d83c50b420c4c46a41cf849a023a012c08d011e00940e785551121073e012808d011e073c2a68890839f00940478561039e09341b7836b1c9622543008858839f009400e803103b6005c1b481cf1bda207c44a880110b1073e01291b9003a00c40ed836f06da073c134861d25de19dc75481d3057e125c3ff8887088e22620e7c025237215840e7801d0062076c00b836906d6528443d8de710062f340eb8f430c7a194433a8de91132227443f914b05a21f643fa86990d2e3a9c6d341d7804a007401881db2942200c174887b0c36226444a8859110e452c12988010fb621e4552873304ee1ffa0e7c36f06d61ab47258f98804b023c1d6808d004a24fc04783f512460db41b59551089249044084025811a079404783f5002e0da4018801d0c6215542a68025039e17440ee8c531762369c18f832c804b023c1fa836f06d6009472586c3056e1af2012c08f0a9a0eec2aa863103ae02340f283f5078a0dbc1b580250146206418a81df0536152435085ce862b028c05f8631011e0fd400b83c507860dbc1b483bb005e0dac145828f0a921f243e7912d1e8604bc18a86c509460d74aa74315811e1554318836f06da19dc33741df811e0fd404681e503ae18c42a68025017e155418a83371032077c15e88670c32066442f42bd86360d7a0efc08f0a9a005c1dd855507ea0f0c1b48031003a0db401786c525fe0d7c18481dd026622040ef93bd1ed6134415e94731a52458c6f54025802e0da401283bb16ae307406280bb0ba2044418f82ed1ed61b1219bc08f07760fd401280a3018a02ec9ca88230d890c56046801706d20dac6738c79014636fc18a808f0aaa005c1b5836917d62fb41fa8031003a15340e785d103ba0c7c6f3832d83f651cc4354315811e0fd44918835031a065c0cc884d10223dac47141d7811a079404783f5002e0f141b4836d07760dac18a8c7903ae0cb449f85c90d3e10b4aa8432d8132023c2aa801706d60da45f683f5006200742a681cf1dbd075e78c86e70f6a023c1fa808d002e0dbc1b4836b1c46174c908893d0cbe152436281d705364bfa18ac08d03ca023c1fa801706de0da41b6836b062a0cb464085d3127a1554724854910de0a8430c95391e525582196c08d062a0da400b833718fa0cb404783f518a60cf404f86df0ec2526a19ec369002e2c9c59183c5078600ac1dd8147028a31ec6c18c6c866f023c1fa8017078a0f0c1b483bb1d8e1a7c26a87c9016e30c2196c08f07ea005c1e283c306d20eec1e983d507a232046188c7d0d3e135405b87c8862b023c1fa808d00ba3c6401b86df0dc61d84775838d2ab201f20f2c08f07ea) (q (ReplayFast.packedGroup 6 0xa840da4019805a0062473cf5b226d239627c839091c705949b742898832104c27641e3873a14fc1f395210f51017e2e9856b047e0f6c6b587a7229e36ec7a5915d257e16e40f1927d00be0ce4144483d80ba05241aa883d1b7123862e981e491b3236473848dd83ee4e6a46dc35511a123663d68e912571235e8ae88d58dea27ba469d1c31809234611c833d1e5d023e0aa90cf011d233e97486de919b00fc93048c986fa04fc05086e70d9a4fb2462d2b919a1230e24891ec91833e9491448b592f222d245fc59906f5229e44a8ea1012e0dea352c3ef048a1a92414cf032805207e9e588a6901f53744074275858209d2201c81f17c1006600c84028e6b148c4144369a9ce0da20edc63303b5033e23980ce8c13013c50d42878c520a1a139c60904e50aae15587348937025c24d442785460a7c123829a819f033c21348bd81124f3a45cc573224122de3508af48807100c25584348b9f51742e748b5954625f2458c8af1a8a370c0b28d8a915f05bc68d81671a150d860bb8360915b26e44eb825713990bae5068a0305d627da455c8ab141a270412889ea915722ac12a8253137922ae4dd825713b9229e7d092e31d41228e50389f313f20bbc4fa48a181964cfc09942f395762b341798ab88b9f4b5412385ce913f391480241af809e4e340ee802d035e03a49be90e4913b0d341a485ce9137276c4e489ca9133032c02791a101e108b68cc822c866f103419b40ad8dd602b244ac65b05c122467d092e305c101d603a8844911f01249574399854210bc1cc4579835208dc73245778af215dc2ed488ba3263fb46dc4887801236e2442c41f2091084e0d4821290e71b947468f310dbe1ddc0a3816b07b221cc5cc48838e061c0437c8e6124192206021884690ff010c43f4029805245da43fc4f9108d1d0e3a182d88fb71f6c12c487b82d63d5243cc355222521d688c929c90e744644e148719e9238c2207c14b29463a3c8234409881e10220a0c45d0282482a437c471093121b602a8ee88ac349a427c856090d7153c2e448678ed21b746dc486589c2099a430c29510c105be0b5816e90ab018442a4863a902167242fc1411f5121760a2907e90b715dc7ff45538d32154a42cc47908f63afa42ad41f2115214e36e875f275521461e8949a909b051c5f3484b819a032c23e4847812e032c0194845a99e173241ac2211069210e57e83f515d51d3e02780ef29921d3a41ed5010db120de34f84e909a920d62978e809053087c7404823828203da410c16302ca3c746c64369a0f2106c20a90bf0a5e0da240fc147028a385a40cc0090b45205e2118c22902b495c409c4192239204678e924703a9203e6b09343261e4e0a404c417094a4852403d1552665200e941821f28c5200622e93e08d43006491b457f8afe1a823ffc40108591fe695c8cfc8feb13fca9e47f188de0dea3f0c6df258103fe07f81868fbb1e7437647db83ee095c95080908fb3265c8ea46a58d4a173a3e3c2d31c111e961aa8f368f471a644f347a182ca0b4c09d94908f3311541bd474fa7ce461a3a6c92f1bed1cce29a92928d330fac34c46a188ea0dea34ec21f0fe11a6623a858306f51a5e38592a887070e0ca554695829a3452344ccff0756308a33dc21f226519d60d393848cdf0a9414f817f1e2d19a629a850e845b024c116428185021fb2328c69f276e1d4a325c6f90e3a524231ec3eb08d63c5404983c30b06056c7c991ca8c4b15ec84242ad8af60ab41f7921a8c470eac6a4462188d60fb41bd461d8b323412140c23705021bb230cc415261e3f8a306c1b9262d181e1b284572316517a300c6671e3d17fe0a685ef8196176630783ba8ba31c742d145c589aa4cc426745c39e9608fc8d345af86aa4ee22d1c23922ad165663391c5187d164e00c919a8983130471e455387d6486c741837a8a6f05243a692f68a6719fc75d451182925512265c149027a3102260c16302ca47146ce41c98982132c3614017802e07220e6c0170399074600b81d08a1b005c2ca44a5802e1292276c0171f8d124600b849081ff005c07f44af802e520a255c0171445126e00b910c81f7005c07d4499802e3a1a1c8c0170721125e00b90de8873005ca774437802e42a21fdc0170b850f3600b922e8793005c78343c5802e47aa1e1c01723ad0eee00b8c748773005c87a43b3802e39ea0e3c017038d0dee00b83cc86df005c72a4033802e00ca1b6c14100e50dae72991d486d3087c33d85a286c311dca448ee28697087c932433d8dc21c7452a4175a7da47949ee80728173005c0ba80b91e390cde9008372865b507c3f6431fa08a376a18dc16328a5049e2ba8239024e11741d993ea862b0d24764824e85db196c17242d187660ee215bc7bb26710ad69f68072855b005c2bd8e870792421214dc631285d0a160a58db284ef445c773424d88d64722116cef9082e056c809837b2a21080e01b803b198107ce84a875483db052c7eb41e78ce6421a0f2c23903f63cb20c7c9590326063c0c5895c83bf025c23d8f5e83b7187c7c541d7a6124a5c98a92670a9e3a8c10141d382b6471c04984710371073e01d83788373005c0658049222204bc3078187225a03e408190c7050a03a2001c06107aa414c0018e6281b7107c984408f802e054423880cb22aa183c78e804918ea128c8c484c5011b) (ReplayFast.packedGroup 6 0x33ca46ad13d2731230e23889ba8667139487f42b580ae4004088803903f6427a087c0ab1186347c6c18dc1161a030c62b90010dda1c7487d8db7021e433c0a682b4821f00ec02b90010dde3bac03e810f1db607e40fe86f30f7e1cb43768757047e2eec5df8dd30ad6174c46a83751b7609747ed840b0822191419985011ce92c366d58fe51619360e1d390d30a52374c6d580bd161b030c62b49e7991631946418c7b20ca3232461ccc501575114055481984722af230ec3a107ba470c049861d07ee230c8a341e998a6371405e8da682df174c0f440ab815605bc68e80c3185601744f38d1d018630ac58683df09ca206477c8d1a961b0eb41d38c2b1a3601741fa83f11032279e69090ad0ec61da40e9871d0dba36e468b92bd1619206601d8b7516f211ac0ad86791f5643fc7298d2282df206406185a71c1e247c0e98181047e279c6e5816f049628f24f3ce491e9631646e186ed0dde00ec6c1481987e20fd41d380c3012601248e3815b126220640e9807313ce39242318c551b7e23547f28dcd044236a24f3cc591b863f946ef8dad219e375a40cc15b08d63c5433c881918aa36fc6ef8dcc903311ac0308efb1e96391c36986ed18b636e438e8daf257a279a37acc4f03d2316a055cc991caa510c7078cc707b6330c030900f0ed21bd48b79273015516e62dc87bb0f821c7437a8819229d39561d680c49b071d5c77587651b05394e203865f1c97174c9e083749c93507c7a54e478ba615ac11f80611e9616ec37786930eca48d42674ddf80764004376875720a223526c1cfd906e919ee291867a9acb082caa04d058aea08e455c4b5f9e062d7a63ac16328ed2f2e110888f17951c36386929e94634dcc5184c0f82c6059478e8d6e93cf024c235849b06f648244f34947812e251a3fdc4710ff50ede0a4840d076d2fe6206844c90ff053c43f4bf79f1a469439347fb82aa128a204c4090ff520260ae880897eb0d547b492ba97db04dc307873697cf0594a064be381464c925f0c05101ba0dfa48dce61123520b611b882d1cdd1c5627f871494af09448ab488794ae29ca0dfc887037d2f7e73793bf0c0a168c99c81ab0f231e4493d4bdd88ee0dea52bca5715252f3e34f87c90b960f1c1c79054979701cc9f68e671b651f1e3e38d8e87cf14fc1f390491cba10ba574cf8d18e10fae1f58ae8961b0ad468c48c186aa2302314c13901ed189e30e90848b7b189c31485bc8b571ddc2d548df9d964eaa325c47102a217ba090c2d302ca192c37691b50012001c09082188b57115c2d588de8997132c6388c570276311a265ca5509963142575c13f01ed18760ad861d238d2ba634f85c8959b50ec38140258c5e009237fc5710dfd2aee01d9392957306a483b9228954b013c4234aa382ca43ba54cc16521d644c248bcaeb122e264a507d0ad0846283a4cac995130a16c44c948e7a3723fac2b146ff827a117437f451d9532147420d88e7204d29560a4814300e5289e16f842f08f204ba2ffc47707d617fa4a2c6e10df24e248df48a782de251232dc6590cb50b861708659114d1f5607594db0fa9176623b85d8941b46ac3b147a986ca283237fc6ff0c010e761ce8e990a2a4ca404987a903c61a640ed4a2388ee17fa50dcd47219e34a2506c5710ed91bfe16986fe93bb48ec6d9468b82ee04c232dc65b06f5080613f821f2686053c43f820122be4cfc16d868b065122668978ee522b921fe13f88988f6f29b405189dc87cb174c7d3823f0f6e1cbc7c643b78cce142c8b983e50eba0edc9a943e5a40245ca1d2c3e5074a4a54035887e940f052426f8a068b87174c2e1413188ee04c2503c16b27e24e6202fc05f1a9523164628cf6940708ac45a49f98a164d9c58649f7806617d40da405f813a1b7c73086e70f7e1cb45ff805f1c6527d64a6809c93df431c90f80ea929b1b9c4a686de93d73e9404f405f9802017c71a49e78ad23fd249bc041126d2726022893a93870b3c7fb49c1871e17224dec365123924b611f83db0aea0cf44ce86ed1259125649084948c1b024c30649bb82a224ca4dcc03b21cd265e000952c92f30e740f1932883db171c85781ec92b3082c2b1494d8e5a1efc730805e92973c0c5f64949998254dc6d94947819615cc40740ff81fe3c724a2cc2b02ce30a2055c16f0155250e2708882927f11c40ab893f1e39250601f816b06aa051404e86e51e623cf249fc60f26424d2a07fc471012e013c0a8860f01fd24f6270937891070f64231813b110524ee1058d669107220c9b749378a164e948b941e98ad607a2499d0170c1e081c0c3476d87a21db2498c299052e01dc1e4482d905a1eb40049396925b00048a747338e6612da495c40d227524a62069067201d249e1f393b491ab0d8c46a90009247115c1ec8922924b0d8c46a9398924705ac8048ff892431b141a086bc923b23547a5491ba40636ec258915c9233490c9f48ffa922f11045724915804203c23eec7dd273118360a6933f0c19244e03b80328017115c2b88e97001650ca15bc3d7219a0ada37bc2df0dee03c2488c14b250a07b2487c4e115d124360b5931092170444777490986aa3ac2482c45709ba199c24249018222138422648ff88ae213247ec65f220123ee27f936691f33ecc78c48f58de602ba479d2c5253923c62e6889d1d5923b61ec8e5a91d3)))) (q (q (ReplayFast.packedGroup 6 0x1eb43938e7104b613fc0fb86690ac50da61ed8e611cbe1e0c1b48f4b1e8a33ac67383a5196116f62e9823f07b64b0437386df0f7e39842de891b1e96253429a929717d10ad660e8c61007a0ad233ac529014e19d40228051074e0e0448f837f09fe35ac6038df71812420ca4586898c3220aa33ac52917da499c20a9315047e07a42d380a70cea1a24125822916da24b465c8aa319ad2db60a7930f04c2271c7f1814716d922560b284872272457243ac2a5053e523a344c6750fae281c34494d903ae38da344cf4b0dda1b8496094d90d1119d698a84ff07b6174c41644bd87be2f721acc6e51e621b7c3bb814709c605ac43a913a83d3359c0f480a7181e0264935810e83d307a46b3835920021bb438e867519822f2c6b38359097907a66b3835920021bb43d786751982029c08780791b8a07a47d390fb1b650d66607804d205214a480086f30f7e1cb437687af014e19d46b3810f00ae3f946d78fa71d2e0d62097c14d019604bc44a93129acf400437686ef0e3a3baca7990d6981f01e45f6c0a701891b46053847f0159089e026814d0c32089c42b467587b61b4207fc0ff0cea07525efc11109c6501a592c099028e191a3efc40d20d909061ed82410fbe508a590d33f228d2c6e0a58667299a028203bc09700ee211a58cc4771f4624e254cc13d15312c3ea558b0f0f12001482b4b0fa95652ec3c64b0d89d232da518c13d02ca407424349f5a4ba411a3a8d26b19210d6611f856b0ba636ec2c792bf04ba0d643a8932c923715ac98c48f18ba62f7a14dc29b11e10da61ed891a84030da410042b78ba60ada3b6c3650ed906e60a681b8938b0f448be45e5827e51a20efc5f103bd17762f285dc811f399c04748b987c24632013c3e125590066013801890b70f2445c45e78ae2216a00ec3d1003906e604b81b883bf179c0ef427787da09da48ec3db240517762ee85e30bbe52b203bc0fb00ed239e3dc810101dd02f649680bc8f4301441c0861924c502f63d08045197a02f46608cc708ae0d8c1ed93e4817b02f48488cc8817b1e840228cbd11ce02f460b48e7998e115c1ed83ab03ae3324661856b06ca1dd439290308f4324b4a6c8045197a33043d08c1723261d7436690308f4332f4a6c8cc1008a0d8c1ed857527ca0a0422e8cc3074a01ca368c23f138916ee1ed85ba8c8b199c42f807c897b3f946d342b596422c944fa8c7e82ab0d5412c40ad821e011448f80ad02aa11c48e381d32222183c27290ff0622338a056c0c3015a0ad406180ad097a399c877816518864d1462544bda38e01240ad94df15462c3c877816b189211ac1ef84e50cf2089a056c3db0c8a044411f84bd200202b46ee8c0f0de6399c3df8ded0ba636ec961869306a2360a322cb1b18c22c6461f8363047e05948ae86ed0de61ebc38e87bf0f420ba47338c690ba6455c6dd93b31ce2235c0d686450c0a1b423d0cc3f02ca4574376871d0df21e8462f40ad897a02b46b7480587b615d412081a92a1602ba3eec2e902ca04ec51887f70f6d16e61aa91a50e4e3d3a056c35502ca04ec05641f383a60f7c32540ad9f1e4572022c10f03e62d9c6518b6307b61f742dc82410a52148c67480ad184201141d6820b0ac6159c402932b0c7618e467c816b09c24e6437786f10eca3cc48078cf11432359c984854311ce1ad408580fd054e10041a58bed033d02b602b80ad241d16e63ee81f31946043c67d823f0a5233a425e8c210b7233e49cc86f30dde1efc3b28e0d201e14d494b8cf08b7314a467485d3047e15ac1ed891d19e24a5c29a85b8923b0f7c1b1891d08aa13a472344bd87b612f23eec1f31946043c6698b0d0fba33e2586cca319a63f946108aed875a4caa25ec05709792b868a08cf88b77090473e903083e7043c0f985bb0189296e66d82d31961235604b847101fe53040ea45c381f6045a2ddc3ad0b86296c46a85ba94b70eb4a2185290b86327c653856b06c60eb465083d3111232942708423214a325c49f8f1d193a08ac7ca8355151d22261d68e0e8b870eb42e185230416550444485a7049608fc49dcac714b6095c55e48898d6e52f498e45c38b864a5c29e804512764c241ee83ad0b4e08fc7078e450be211b4125858506f6025c7f98ae08b870eb42e1468d89d61a322e1c23f0a52383c2e18cf519ce33cc2e99399124a1bcc231872d19663e3449f8cdc8b8708fc2d38e4919fe170c1be893f030232dc125888895c320fc527c16b149d299632f944e83e707cc0624a4f82ca32da25ece7f241d048609d812083e7043c1d681f3097a510c2ddce0f194a138465084231c1e13ac341931d15c20ef4483849e897b07cc6538c9b268a247c64f437989d62bda0f9c3ad288616ec1d683ab263a383c58683bd077e12f470784eb0d06421424f84a309fe101c09b81f302d64e6427086f11e6206841a882570d8a156453241f399e607cc1bc44bd961a08fc1ed85a7077e0ef42758683210a127c27f8407097a33cc0b584e1149e4b0c565831506aa505466e44bd9cd22bb437686f106a21d5c3cb86c10d260de40b584e109790de6675804106f116ee2dd88d5875a510a2ddc3ad123e383c58685bb19ea392467f45bb8b7633cc673850b11a916ee2e9856b047e018473485c315da16ec37683510d261ebc9a08cdb1b071a1ca244b0d99a2392466a49bb81be) (ReplayFast.packedGroup 6 0x4c5202fc9a11d3e29da006c05f03d201a4733812f001a086c113816522ba1bb438e80c306d34fb463842278186311a10dc099014e089a006c0690186003420684e3112a08fc2d380a7049611fc097805f00d2399c0f48c410996281c62483e501460bca097c05f00d200341b880db814e023e447808f1cce030c05683df0b7902b6065814d009206e44f7923f264204ba034c00d014e0da402f800d03d2138c206889500d219d406d8c15015a086c656831b84fe3eda10dc4e3001a103444a8cb707be15d40f48c15050232cc1d18b0d07ed036e02f867500d2003423f823f06e20d8c05380970196053c1308bed23ce02b406d8477078212f4771860f10fe0b3c2b4816322ba1bb438e880504362d4c0d386d0815b00341b185750159036e1ed8b69040233549f2945521dd02b61ed9021273101a6271800d081a225423f823f07b6169c05380ad0e6e058403480db196e092c179c4e913c9036ea12800c815b19d45f680ad15da036a094c4e916322b04094817925fe0bca15ac3a3265502b627180ac81b7036c2d380a704962fb404b800d09c608fc1ed837d0aea0d540a4839708aa0ad418d83e4872f0d8c8b6431b8b4e029c125823f00be0efc2cb8669075a082ca628abc856b169c053824b00be0dec1d68523157a2b1435c94bc81b7169c053824b047e089427183e4815b3924503839701b63372034c16b260244e4057405f83d2029c11f805f00d2026415a847f015a4af43eb8355257a169c053824b01860c6a232c4c503a50c6e3eb80a703e61f7462542b580d2017c0f482b50636030c034431b89c60034206889500d2017c0f48c4b0636054c3eb8a0704821d4218dc06900be07a4271800d081a2254625814d06c60f6c63490ef06364f92034c00d014e01a423f836880d30034053806906d35094022406980be0034271840d112a01a4a128cb880d311941b4805f001a0dc405380cb08ce1f5c13f887f029e4d0c987934b23ce11dc23c806904c217ac8af85f90226186c15382db10d22a9c192446789c608fc2d380a705d2092c11583e488cb138c006840d112a017c232846719722e745cf8d7728da051c83692530c0a141422d84590ee21fbc33544678b4e029c12585a7001a0dc411f84e3081a017c23287d7261e053c04b836307b608a453989c714e20fcc0a3915f19ae16143cc93e488cb138c11f85a7014e0ba4117824b07cb29cc1fa8a6e86d3017c00681e9284a309202fc00d00be029c1b4847f03d2026405692bd018611fc2e9856b06c60f6c05381f30b72310458e8b1f02ca469441688d70f5a141c280846508ce19b21b4c36900be00340f480c30ba608fc1f2889922ba319437990fb0e5a2ba21f2c16302ca05ac62391c519150da602f800d0ad60dc40f483db09c6103451887c102de0f942d380c306d243ec620824106f90da60248093187e319c2ca8c5f029a032c98783df08ee1f54397837a80bf00342e9856b047e0f6c053805f08fe011401f8d6b0f4e230478784b506d2141c48d8dbb24fa18fc3f547db95e60fd456f405f801a174c11f83db0b4e029c5f687db008a00fc25a836900be4c8c48d47db801a174c2b5823f07b6169c05384e3081a28c43e087db284a092c5868aca8fb700343e08bed00860dc43ed814f0ff621fc13f845508ee1bdc48e89bd26121b7c9028cf28ff7174c11f85a7014e092c1148a748fb7174c11f85a7014e092c1158a748f83115c49244c582b64af423591c50196126c8aa84c50ff51cbe8af85848da3019c4404675a5ea0032334c3ad07ed17668ce91d48b7b399c511450f81961762006c50f013200340f480a723c216f4061822718f516f6006850f23c2399c11f81e909c616f41ef80c318da0d5496e8a23188516f673380c318da281c63e45bb86fa217470f450f814e143c49680448a1f00340f490910b76148c4968c1d04160eb434e8cdb140e143a2ddcbed001a424427180a70b7a24b466795170b7516f61d69309083e24b41cb850fa65633aa1cbc3db02d623cc9cc4359828e0d544f592c10dce1b943968f310fb5089e6c080ac801b07a4006822706b2030c63f4359844e00340f48359018643ec2e9823f17ee31b21acc359044e003404c81e90da2030c63d4359844e00340f483e506b243ec0618c6c86b3030c2e983db18c243bc75b85bb0a1e05ac63c80550a6a4aac1d08396844f14a4113424187be126a113c00d013207a4368822704820ad60618c8c84830034061800d044e0264368804903d22cc46328b2d074e0e0499485b918e218645518c46844f030c0f484e3048231a459d8b390092029c1d383812652089c8778165189509062e9823f07b6169c053824b105a13fc74c83f5159503fe27f882c801b07a4053867506b2011415a82411c4e31fc410915d0dda1c7437c823f014e0eb47078e2b0aea085407f800d27fe3632120c0a70482011215ac2b51c4e37b441090ee856b029c02287a707b608fc2e98369123614d40fb8d6b09fe0ad41d6856286d31eec3e087bf0dc21cbc8fb91a9013d0d6633a81e909c60d641b4892d19da174c11f83db0b4e029c10583ad049620b427f856311522b2c29a902309d2115c6754369925a30721acc1e90cea0ad41ed836919da37b48ea86df06b2398472f8e2b1e963d1471083a51b190da61d6823f07b6174c2de8ccf06d2)) (q (ReplayFast.packedGroup 6 0xe0c6b78d8b22fe361a1c1c9b91d0a35d210dc9e704361dc41b18571046e0abc9ba8c66855f0f64231954d23b1086e61f80df1889083603381590092029406190fb014e032c16e8205837211e44f7923f073e0abc9908869061a3e1c8af841d036a187c868807680cf029c03380c482373e7c63e40678236029c03392670752101c102913b0436478c10695031b3e000c71b420d909a0ebc72d420580ce499c20383a9023620b48f1950309c6293c102813d090e1e147308f4922de33ca102ccb32a5232da033c11b23c6019c102820c8537051c1c180031c3d08360a38f71041a38840018546841b051c7b88147013e1b9c36686df0c62525c6c342058236019c0a3804309c6029c065814f04c2479c1d6820508ee3b8c307816302e6109c10692190216089a102c11b23c6019c0a780a704c20eb40a3847f084e2264114809f13ae21cc1028e1f292e38aa102d46d21964cbc2c58e3680cf478c08d80a700ce08140c391d3196612a43f68b0d0b2e1bba102ccb119da339ca8b845d07aa41120c3c531149e45a444a40678086046c23f83e1014e025c065814f04c2479c1d6806708ee3b8c43f860f02e6109c10684af054e0a6c2a082050b02184a033c3ad029e029c13091e3023611fc1f08895081a109c44c8066801745cc005875480cf0eb40a782610196010c1148a9d22be019c4f7933f0112185430f856680cf032c0a791e704c2025c02194590c1e0dec0c3806711d20f2a44cc20b200621fc9a1933f0c2a149c2b3489599d654a46734547a5ea3632103c3a3172e0f848e193090196053c13091e7040e151c15381791dc5046e053811b018921c664591631905046e08d83a92a06046c79c9267105a478c44a8529014e06044388415085a36646c882290ea121c609c920729d621c436f489587523ce465a8cf129f21bc43cb937f2a0633e2416c0a70437053c130926704364c5208dc0a702360312415d2fd26ed06ce6cf89b91895046e08d81b319f6389c8f190bb1c6506ce05382dd23c606cc4158e2129d63632415c0a705ba00fc37a83891dea398c71b43899b3e458c6ca41b399ea458c37a8cfe823720140d991e3023620ac40281b323c6046c4168165071120b685d8d90871348a436f8e610dce1b348b786311b21046e6748cb519e205941ea806129f21bb437786f10e3a1d5c3b28f310712411482091590236001488c837490573624a758e1c904b3bd48b18d9090431b34318d2cf22b106ce40280a70196053c13091e70c6211dc771887f0c1e05cc1d6842700ce0a9c10688810a8208140d986138c26158a318c14f0196479c053826100860f842a38ae10c6221a4a2c82db078e48744f780670226220474482a68c63058c4768e251c624674914454780864a5c98486310a8e10a421782a708f2183a402c3e11a791bce216949f292515260b289ae8a6332dc8b18cb28707029c4588ec51b0d0b761f0847129ba0b74379854886273cac33383830a610c26394825a85af05340658313061203a4a9d9312838707ec16b81c29003199ca3647fb939a1fdc4d247ef90021e1c47142078086044c10390c717b51fae03580cb008611e44f7808b113d1f0607894db25d91e9e4b28a47032a26c23d0c1fb03851e6604b94508f0321cc960477198f231b406f92bd18c110c6272846b08623c823a8c16b084628d2397c4e9200d0a06643828118d11c961aa93608deb139418d46f389ca3c52368c4e50c791a4601d816524e919f68b18cf68ceb00ec93a466d82ba358433e833287770e84069899e85bb0f84238815101963c740ea860f0776061c16e82a509d61472069c3e10742034a05ec423017919ae49f864a8a9313941f080970a9118366b0867c8c0f0e9c9948415009a0e0428a852507c2109c25a8f5b0cee17ae34d85cf201517761d39329009a0e0428a8525043618342d986908b73044438345978eca516a25ac051074e12d22cac3d51531152634c851d88e2025c7c995128a0b0e9c0288699096b0e048c2837e88cf38f40018e38889f04e401b946e87b7003449a8c4c86370eb4909423f8d3e2092113ceb5013d086e213861883d30f5400681470c0e3b14716816307be11dca2c81df89d22c620d7c37f07ee101c89d94ab1c3104be2ee83e1073640440ef91c3082a147207fc3dd0742470c3d040bd87121d9c3bf845080d305944a2870317cd017e2718b1a801b0034053805f125a043a02fc05f0186017c0348e67001a07a41ed80a718a24244047812700e501a602f80c300be00340f48c5b0ba601a462991a5081a1eb437a8fa721f63142034cc5b0ba601241ed882d09fe0e0202fc47f001a07a41ed85a7014e02f4125805f125a305ca7a8cc1081a01a40398127063632fa034c00d03d2305c05380bd047e032c04b94f5009e169c291820b075a158c01580690a92457c5614069875a148c10585670c6a01ac98491ad1392220420f84db0216069c2278e770e4a1e0202fc5a7014e092c00680bd009e08fc23f81e907b624b46648c170ad6174c0348cc106c6103402f827f01fe01cc22e9175206e13fc0d3915281ff003405381e9125a332460b80ff0179017e664822b2a7e017c53840ff8ba62d3c11f83db105a469427f87ad0e4e3e9c9df825d041632fc32f8351029e09fc19282db035d01a60068cc90ba607a460b83db01fe) (q (ReplayFast.packedGroup 6 0x78e90386e710421b7a033c2050189002e033800b014e078c2ff8427043512be27487a2884f0f8441c87f70d3e13a4a8184d309aa1004a9790348437078c061806700160816024809309d21e8c0ad94df0c79078e05380c500ce0486274831a8163478c062406780ce02c40908111074e078c0518be112ed078e058800b009248f42948120825f11ec1c0921d1fc50486005812106fa02c40338079014e04bc102821b03c60124056421b80ce0484097820500160df405880a704360d5408880790776401c09b84db034a1c14775924d1b161bfc712421b809201e4056420580f238aca32821a825f002c090837d0162019c05381d3025e078c10243b7827626b47b7894e840b044403c8e2b1c6e1a442a041e3840a49340f186d302ca39846c983d50fc908166c5859b1c3d078e088924d00761b5436c8ef30eae3cc41ea8375273e364a097c0b102b6019c03c83ba824302c40248067022201e400580a709c205ac1ec89b925f243b437786f1026e1d9479894df215a068c1aa8121123e06cc70585dd153235f2090c3bb1c0102c6607806780ce048409780c30366078c64880b118cd078e090812f0366030c005891f10e254a4637890d190d06ce0f19010825f029c062800b00ce048479c931523c604bc1be81b319fe38dc71d81450b2d06ce1be84ff0366138c0a49249137633520d9cdf501be38c2097c00b0242478c93389071e72019c117812f0fae16541aa81b31c6504be0058067045e04848f19267120e3ce4203812f06aa06cc48683d91cb633c20d9c0a70ea2108c7ca8a90825f05ac097952922763372097ccdf1c1617646f0412180ce002c0538121018606cc1be8c9118fa319c1db8c8b03a604bc6248c8529f23b6474541b380ce0484061800b014e13840b581b318d21f5c63f80411106312c0e98c8d029245320d9c16b09c2019c09080c30016029c0d984af121a220c4f381d3188a310c8328c3e8367019c09080c30092002c1f0812f0366243421341b398da31c462f840d22e61d541d08ee0825f056c1dd412180ce2fb4005822f025e1f5c8f1812119fe217471b41218016029c2ca8121071206042dd412f801608bc8f18805025e0df41aa81b3028a027c37386e50e963cc430984e30cce0814488928f060211540b194ca8c2737d4712850b21a906ce66a8ceb076e33e2097c4e102d606cc3c0812f0c0f458c70541b395c224340d945bb89c205ac2758a3687130f8432541b3a2c63372097c145013e3acc43c40678016019c3eb81b30712030c6488b3909c205ac4419163189604bc64343898366019c00580a7018a1f5c79c91e30b7638cc8b18e3a8367002c03387d7009e029c1c480c3192231fc05684e102d6220c0d943898016019c3eb8389192231fc4a08c248b2b54a43c08cf4824304843eb43898b2a002c3eb822b071204842ddc1490b2e33d43c08e368b2f54a483f8cfe87130f84053866b014e060400587d706aa505c1c481651466022c1fa883912c228dc219843f1469165600587d707c20e8ca0b812109c6151c67f92f51c55151e0b58ee10e024a3a090ce3b19f6250471340678a52013c00580a700ce030c0568571046e0484803842709b6248c1be86ff189104862a3837d190a31241ea81208a8f05ac1ec80af0dda1be425793c922c63112257d16318dd109e05380ad0776401c0ad84db191631c41338c46876705944a140ad83e60534056885680cf019c5f64383a58221cc1be4281987a38c2106d16306f9019e005823700ce248c1be866723c60834a3685ba841b138c44a840d161d08161aa8667029227344ed86b913a9019e8f1880515c2525c72d83d91c61002e005806702b2012406194df014e181a058c571046e037c8268c850d9a05ac1ec88f48017019c87d820d001608140588067041a002c10281590092029406190fb18fe0a048e98c4a8503032c1e08ee307660c340b987d50ad2160407486370502413c868420589c643ec102811128ca0e0c0e187071add070e02b81c28707056406583c11dc60b3c0b19196840b030c87d82050706318462181a90ae208dc0b2813d08ba45648bc87210dda1bec054800728cd0e0e206893723a630fa102c1590092029406190fb01960f0477183b3059e0c340b1858101d20e7c0da83cb00aa4652005c20d00ce43ec00584270163015c0889465038637b2005c20d09c611fc0338159018643ec005811128ca08141dd8383095e165470f400b841a11fc03380c321f608140058c7d188604f4058400b881a474c624800b187d08160ac8049014a030c87d80a701960812106c06702b2012406194df21f6083436885470e9a32322a3c0670092056406194df041a1b4487d80a70a8e165c3098d89298e37a40b2898d2445184e9268e850da635cc7308f4c8b2f319406f872f1905151e0ac8049014a030c87d80a701960b741e08ee307660b3c18681630ad23e1c203919718ca31ec28580411e7e45cc9b1875c841b019c06190fb014e083410d82dd084e015c088854102ca08dc91186ef1dd649343d08dec8a8306cc6c6442780ce05640618c9122c60eec643421b991a389c4dc8e3a841b019c0ac80c321f60ba410683bb04360e0c0b28427095e387c06f8dea895f0594088805709c24be423192770dde379c77587a0884f04444dc803b1d0a3bcc1ea8df08707) (ReplayFast.packedGroup 6 0x31dc6c28165293a382411b924d0dd6488a089c0c7011601a4001800b001a029c0c0821b02260d540ad81150222021c1db8da0822b003462683b31925044e006800b018e086c045800318ee36141be84e108c626e493b8e0921ba3842063c0690006029c0f9408b818601a605380690189021e08884e102d64be487481a280d3000c005800d00d2021c0638113011638fc6d184e302ca251438188e281170034005800300d2021c063811306aa058439b80a7013e1b94798811509c6367404581650ff60674117810b1391045600688e31b3a199c924946d09fe4c546c741139c2e3614271845d145e21341838e08818f00346818cfd1976339427187ee810f222403480030016003410d8f39010e02241aa8145013e1b947988f55033a13842228ed51c5902266c2837d1dea3822043c00d197633941d98d00810b00343eb8da307663902034c0030016003403483df010a021c20180891c7e1f5c27192c10dca3cc47aa816303bd02260068087008611dc1ef809f0dce1b943668f311d1a02241aa80c702c605e40b981a11d8a136c2718e351e2a302c70940c7938624e2044c3df001a385c27192f51c120ea40d740879a0633f467284e30cce052404380c70919021e0a483550f1a1e3c3a5870b060231d4947408580d20f7c001864a80d3000c005800d00d202142018087011238fc3c08e40811300342cd809f0dca3cc47468f5502d638f4a558407081a499c7164087801a0e0c70b40859a06021467e406980d2000c00580a70086032c0a88f1d1ad2230c074912d020642d40e388d507e20242034c00300160034053810b00d211fc27180870112340c3eb948b17e9022625480cb09c611fc085811308064b0411386e502c63cc477181a5049603741aa92671c12386420680890c25044e2718ce502921c94063c407081a499c67740878006002c0068087010a340a043c4e308fe000c005800d25821e04372837d1e620d5420181a4810b33944868d0080d3042c001800b001a029c089802519fa385c2018355013e1b9479881a5033a136c2cd816307be2c62012c47102a207546b4860f19c5000e00580a70b2a021400190fb02b2030c125802509c601a40b2813d010e060411b82f2810f029c1258237134d01a60068c4d022201a2012c00d191e04440124069989a070c6bc4025991e070c6fc4003810a1654005800d014e0b5c01280c503c6138c043841d02ca251422e8069145e000c381879303420d440638467062a0454203884c822b499c08a8e2288cf138c03483d9227610ec25c431588ce075c71640c78086060418a84e908ba138c943884d018e101c2238d3b1566221c2ae8a9e883b00343c08da1056a41fc6cb4307880e499a08ac4e90746292a043c00d0016165404281e3197611746818115010e33da08ac00d001616540428025014e03140f18cbb00860e8c94b806b0122153c98a91d319dd03460068cbb1a0254a47a48cf70f0a075c2ee408b99fa3674a758e34810f0f540309044804b002c2ca8085001a029c04580c5060e107408a81130112021c085800d05ae13d42a080dd01a2499c3188703033e06940b28351174232ec6c7840d28da13a4309865f120600943604631801a1b8479585dd00d247bc6c745dd997645c467745418112042c00680a70a82059465d92c10dca3cc40d28351049622aa2a0c19f13461c0c37089b304a6095c9609291197513d616b8cfd1b3a05941134307814e0314089808b00161654042800d062a05fc19f8307083b138c0f1ce3f19fa078c6ce430782c60224085800d05ae067c455870301ba1b8493385dd060e103467780691b1d0c1e67e92291c510b5e16b813d028e32ea16bd2f319f9022e05380c50116002c053824b001a021410d8181046e28f2042c595014e032c987814f04c2021402480a505ae03a4186911113de21d425a42d7810a01240a780a501864c3c04b85950016029c1cf82d7078212f4186858522d63e1c8af84f3104e01da16bc085029e030c91f80a70092029416b800b04c24c3c2ca81b90d4e4c8423c9313061a0c447c386bf1016185425a841c810b029c06280852696029c0a780cb0b2a002c02180e9049608a427a83c1060e150411b896f032a29b22a0c0a70496150227ac00b014e092c006859b046e0f92042c0a7018a4c3c04b800b0c624c5404294a9097902163189267262a010c053814f04c24c3c06580970b2a002c006866b010a13d48138b71028e3032335c1d724ce4c5402180a7029e098498780cb012e003404284f5204e2dc483f8c048c634c3c04b8595001618c48af866b0b0a12f2335c407001a3a8c98485d90cd618f4348d13b0cfb432c71c466b9c7a38a44638e348c63025c005863107820214440916b097918c69a1814f0b2a002c00680a70b3624cc22a84791c8a4c242ec86310c7a051c20692528c7b003471695291c4518c60068e3d1c7e38a471a90651bf117762ee84e90c272b241288a688bbb298455f825315b1166e27084e31c7916562ca815f0b36029c2ca868d0016057c06192bd001a060410d80a7049600342758237134e28fc27081971bfa070c64945d9801a19f468045bb82ba166e34383328b2b029c2ca80c48b2f042c0cd87a68b2b057434384eb09460ef469e4541846e271a220ca9108822a5a10dc16502d63682102c40d126d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c005818107c215ec0b9813702f213fc18d83ad23c6136c34285a1010a2b840b58165044e042c0c38407137e531c4cd8e24830f010c420837b1a76212c2c9865510d505e62bd8e81064216720b9c2e9014e002c0c08805000615ec2c3800d23c61a142ce84ff010a2b840b58165027226cc4db85d513c6175a0b5cd89104a3662094c00d1b3a363ca328c4c823706bc63b41158af6541499584e90d3e0fac21385510d85044e0c7894f0b2e26b2081c3e109d219a4062408da6120e4494b40858016061c3c0932f0535002e0019091010a002a012c00d011a38a200bc00d1926458c644400b814e031400183ab0016003400b8025020638a46778f9f1901040e00680c71216036e97a8c8e818f003467e9465184d02364dc8e3c804b000c01283df09ca505432540259e3a058c053815104c200340058017000635a401282a500620f3c1ee808d1c4638b475e8c80811b003401f806922c651046494069801a32244dc8e38806311c404b837b102600c2012c00d184e33bc4dc8d00802f002c0068017004a0f741ef85d9005618f42068690805700340464025802e002c04b8003001a009425e8569005601a47148cef03d20ad4711406980d24bd423b82e90bde04dc8f786e51e62002c00680c708ee0ba42f78137074a19a44e48355116501a60018097097a11dc17485ef0afe002c00680a719fa138c1258355046e0f942cc81288057025c25e856908ee010c065800d00d2036c7148e0917fa2fec0a7945923ce183c0b982a7005607a494b8e2281b7025c25e856925ea302c6068e1704020f046fc82cf035239aa034c4770086032c04b800d16e22dbc67e8cef19ca08040a7945919b2479c307816302e60104153802b252e33dc8cf902a804b010c00b800b001a009403480af1c521e0471640af828a00342cd803f23de1b9479880af081a27d433e83a300d608dc1ac40af90f638f2034c00d0b3633f42ec81131a01009600b800b0006003403480af1c5238245fd80250c7902be0058003001a029c05781370806051c1308025018d02be001800b007e003405380af029e098401280c7081a432c4fa8e38818f42ec71a40258086025c1c2930907464a5c4698024815f00fc70b837d081a27d2046ce3d22c638d2034c043012e00345b88b6f0bb233949849297004b08044724017812e000c0538471011a0ba403480cb02a23c74021860f07be009489693210542040c07490b7039a005c403408d88e2002c04b8003001a029c03483bf019605440ea8f1d0086183c1ee83df1ad24c84150810301d20734046820d1c210236186946280d311c40018097014e0dec2be815103aa3c74325803121c20984a0a84131026130c75582a5261210c46b4400b8006029c03482e9001602340268835011715ec04b83e106f611ec24b80cb029a2244045408d8016021606d80028017002c00183ab17d9002e03480030af6025c1f0837b08aa125c0058149011a02bc0429071023502be00184970af6025c1f0837b08aa01a4005808d0292138c1748479015e41c4065804306aa494c04f84070dbe1b943b08f311d1a0694244810b0876197c07792330b4216748b08e1f05224c1c98440af800602340a483e10af633ac7be878523c642cc679408d8292138c0b590ed011a031c0578c1c811b05ac271913b10e602348df87010002446475c40c78292138c1f080c7112a044e1d18546818f05ac27180af9efa02343c2400b80d2000c2bd809707c20dec2388455092e002c0578c8b19f238940a29470815f13840b5808d0dbe02bc0a290ed23de31ea057cc21137233a2005c003092e15ec04b83e106f6115423c847100d2002c67c8e2523c60a02005c00309c205ac0058145011a1c047aa408d87b239843bb80af097608c434988b880170ba40059309074628642178fcf06aa20e45224069800615ec04b83e106f611ec24b80a7019601a4733808f00920534448883501174c4c44e808c80d3000c8488068810b308ca328cea80d32fb4001857b012e0f841bd847908f6125c0538069010a0df2034c069000615ec04b83e106f6125ca94808b018e33744958e00818f11c422a83e126120e8c20f8ee10fd63ccc3c281371efa336a045c0030af6025c1f0837b08f211ec0538085829e09842bd83e124363afca744069800642445f680030af6025c1f0837b08e2125c053806906fa33e47128207007e42c47184069800615ec04b83e106f611c403491e30c0d01a61ec816b000615ec04b83e106f611c422a8497014e081c5708237015e1bb437886e10f2e48a49858e1c801733e48b28cf080070034005800300d2031c08981c706aa022c042811509c605e44198da282f30524271800d0fde3134a3292a90386363a08ac4a906aa00346478d9d1c7e1304088813b010f2b340ce408586aa0034042859b022a05e43f780871b41071e0068e171b0a138c06185b918ed044e0348003029a044c1ef850e822701a4024814d014a022c0898355018e002c00680a70b3605e40dc8455038e32540438e40838f0034486860119261a5c3c741c386261c0a0bcc00d191e021c71e4113818e01a4001800b001a385c3eb892306fa0f7c51140c780d2000c005800d0116031c089817906aa056ca4e8fab080e06bc83980a70496363c9e187dc835f029c1258355189a08dc3ee4179801a) (ReplayFast.packedGroup 6 0x15c74b8dc300ce02364978da680cf0f84033404b8006005c025809307c215ec1bd845502360234053811523261d5449790b300ea36a208ac003002e030c025809307c215ec1bd8455023602340538c4f008201d462a892918b2125c08a407587c214fc03a92d68237030c014800318ae49e406dc92f1b5502a624d807314aa521a025c04b002e030c054800301b636bc4978c5a81b7103400180db0236464c3aa8e61046e24dc734872f1b51046e49b8c4e81b715c420683630006036c8c987551e8e24dc6d640a98096005c061811b0006316c02b9193046e1d743aa86cd1cc21f9405490fb07620f640b18ff51bae4714904411b8096005c06183e1014e046c033d0fb00cd046e2b8840d06c6000c06d803b23261d743aa875f0d9a39847a386dd1dba08dc8ac8ff703ee488c0d382cf02c64a349898eae81b715c41b18c59046e0f6422b8f47207d012e00b80c306c60f840148003014e315c6e9892f0ae236ac02590fb01b6019e24d842700cd036e11b80a71ba202b41578072811b15ec11090cf18e6476c09b84ff0cbe0cda030c0c3002f00a400180a700c233046e080b11b7e005c858907f007a052c6d387351b65018605380c5011a036c2bd80a7046e03140018029198a10341f083ad23c6330c1ea8061216639a43aa86ef20560dcc3b2804109fe0e2c65e853512b1023605380c5011a036e001802923c64d1c85d8dc8811b00a40018cc5199215c48f18cc300c200740908cc6805300a4046949d01b502360068003011a00a46e380db02b6030c7d58c5d080e00ec497823706ea36c43ae8755257a13143668e611b7a01cc79387e481b70034001808d178e00a40538dd907b2074c061807318ba118c02b88551b9e187418f408d80520234068c15b00921b4406194de811b247c01480a701a201e404680af809202bc0e3408d81a201e40148003014e036c6e1815b03a60eec046807281b7034402b80790052000c053815b03a60eec06d8dd71b963a141ea8dad257a0df43e5904081b7000c039805707b2118c42a90451b9903460148003014e056c0e980c300e6316442a83bb18a9031e0618c52815f05cc0c3402997da22240068003005237640578dc703ae0cb46e740af801a000c0148ccb1bb20f6401f92290dbe39843b0900f1b9e08dc864899d00e615a43cc4029814e00a4062408d90aa36fa044ccc9197a037c66140299e7200a2034c09708e20dea014c003014e00a403983e1011a19a437a91e309b60224034857b000601cc9148fe1187a1b7c6e5924f1b690236014800300e61bd48f18089002e000c03992290dbe398411b90bb2192372a044c003198e215466140699b8622c482f8dbe805709c49684029814e009616e8388802f3714a4b8dbe80172a3c550825514dd000e00190910052002c001800d014e009400b81290056399c08d80691c523824271835527864b72034d46502ca003464780691c2d00ae0058029004a005c094800d011200a400b800b001a0b5c01280c728e2036a00bc025002e002c00180a708d600ac024815b29be0f7c272866f0cf100ae00580170052009400194ff001a00ac6c7808999de113c640402b89ca11ac0158cab02ca00346138ce500d3044401d924d1de60b4c09d86d5075e3dfa015c00d19762ad41ed402595da005e001800b0052003410d802b0186009400b808d022219d40344025801a399c10d91ad09b6046c0128d8f1c5a220c7044025801a51944dc802518221872015c00b0052003410d80a703022fb41d6802b235a176404692291d9e292c27086711c7100ae0068029001602242ec808d09d60b5c7b8802a811b003410d8d8f1c4638b48b792c526fd0226001800b00520eb4021800d011a086c053818107ba4a54035930904960b7c69e82d701a205ac0448161015e4f0c4d3416b8d0a0d2c2ce84f90795034600682d701a233f2046c00b0052003427f808d235a05aa046c003001600a40538181018a148c02183f3001a13fc10d80a7049602340b5c5d902d6363ca758e2282d7003410d803f06ee43543aa81391cc245bc6cb408d875a4a5427c854f011a213c41f8253107500a600180290016029c08a816a8387131c4e041af8af60f8490d8ebe810b05e40b04029800605ac8f0800307c215ec0b5809306f6399c02480850016029c0d79279038e00a40e18e808053029c001808502d601240d780292426071c1f0857b01260dec005854d0aae172432a847d07fe10043dc839f1089071e049893107c215ec1bd921b211242120e1c59d0146193c23e884b07fe1f020d7c029200d061e1f0857b01260dec024921b02b611b4a6f8399108a15147d78289094d00a600183e10af605ac049837b0092021400580a702e6061c93c81af0d5619cc45c92d51096091c014829d122506be93c817307c215ec049837b0092476c2ce80a3035e152c27c81c30d3611f442583ff13de536c2e141c38b9e1afa0d7c5c90b9a211434d81ef03d6212c019418780060f842bd816b01260dec1d083e7080241220b9c3e10af6024c1bd80492436056c248846d08de537ca00416b814e0314042c0c3010a029c081408580060eac0018805001605cc0b080430af60c6c1d691e3010a3a042ce86b50cfe159c98688bc810b002c0b08737014e060427f8549001614c4042816a82e7000c1d58003100a)) (q (ReplayFast.packedGroup 6 0x11a60018d4888cf000c618444f8006353220ec0031a41103e0018c368813000c6a244038006354a1ffc0031ab10fce0018d4087cf000c68e43e5800635721edc00319350f660018d3287ab000c69843c18006345a1dfc0031a550ede0018d2c8767000c6a143b1800634ba1d7c003160d0e660018b8a8727000c5bb439180062e4a1c5c00316f10e0e0018b8486e7000c5c3436d80062dca1b4c00316810d5e0018b42866f000c5c8432d80062dd218fd41b220e1792141c2830d410c5608089f71e51047e08f939e81530524054874b0e921e343d9902483e747043728f3103e50c3652889d90f6d03a6010801501d10bce05083d10846137422b86df0dca1ddc96f8e8d138a12dc2b6856f208e122419c840923bd0b760bb90da84e71bf437d86cd0dca28848fa41ad835a11fc03c811d121d06b600180c31c1e11fc03c811d194a06b432f86831ab215ac787803f1e7235120d6c0031c1e030c65283f704e635640d6830c84e7000c1fb83bd094604dc24f84071c1e030c652809f0dce1ed473884ff1fe23b546a2411d8006011c2e98e0f09d60fdc50c80c3077a09cc25184a10d06348c6ac8d4f194e1a1c3eb8145120e138408e4273808e13ac1fb83bd0186286470785d3008a09cc16e830d06260bcc48391b28627000c1d58d1a861b000c1d58d4485e72864183842305e50c1e00183ab1a810bce2708f3902a206044578a4c85bb000c79c8d4684e7000c1398d591a9e348c001813723de1b7c3bb937f02a2344a139c683035b0efc1de8862808f06b402380c10472169c12585d3075a2b1a023c1ad0182000c0238d551a86030c00183ad2656354c68f84e10006354c1eb8d1f06c6328c01f83ad04e6148c105869d0ac615d411c809d067a34e429a86df0e061eec43c873b096216fa139c00319460dac69640478006011c06090291aa906b60d682dd0ba6424464641ad800630d405f8c7b1842000c91486df0eee1b9c366827309d2322c11c8c3518ae136c0d68c8300e20e84921841f281e2e8c73b8c4718ca0aa60d38aa484e7000c61a80bf184246b464181ad847209cc2e98c8d16562cbc9148ecf0dce1b7c37186e90816104436687610eb254f427f8ba31cee47945098c650012069c0d686490552171c3b9836908d10b76001827305ba3082139c27306d63192177c63b0acd09ce1398c8d05e61b9c3da92111ce21814366872d036e08e446885a323ca096c95f81ab0c820bbc0ff87e70e2d09ce0018c3504e608e412e87290dc21c7495c8c65017e3084179d2290a5231ea139c2f318ae0bb4638821f036e161c1ab8685156e09cc13f8a7c85e7000c1768c71165a2cc461a8c650aea08e405f8c2121062ae4760829b18f50bb61aa8c5685bb02fc61a42d7877a2f8c25142d18bea178428d8f24837301240a681b9014905560fd8154859717c423a82cb2aba133a165c4750ca60dea15ac5f50b0a357a157c153048202b214dd30f0969073e3ab81ce8503027c72c921082530e6c02881290a3109861df83c70bdd091e04b8b20846f15b42b7903284371174838420da9563c247d3420788c61db2100c2e905a601844ab41f389c61b5a08ec4231439004e3b5811d002507be088941083d74aa47b1919283d308c441441e384fe075a0efc73d03af08e42e987b50e5a1b34738825b1cee13fc91241cd800a40da0e3c3d727c906fe7d3901f0f59061e2b585d31e1905ce2e98f0482d707ec01c8eeb0e2206fa0b2c40d081d050e2e98fa726a24eb2099c03707ae115c855809d00224202094c41506fd048680687e080ef012404983e1029a032c23b849b097a17fc06180a50266160418680e9073e06d403b40ad8092030c056411b8132191c592836c81bf051c1b640dba8fa0b42063c363205d022e7338049111e088404540a986aa199c18040a78d5a173a047c61b243d02262bd85510aae009c354859c80cf1aa42a8802680c34f2c176837a80af11740a193f280530e24987851c802f178c825400d87422e5c29f90d10596157a001c0032122019a001c00d0006005c03380291baa029c6e3808918ba015c8c987550ebe1b740308ccb1b7236c486790fb011e04dc6de8073046e502a033c00d0006005c6ed80a91b8e0e9c2948db100ce317401c80c719963a6427f81fb035246c49829158818f000c00b800d00ce31740548dc70a5236c42bc8f1880cf005c001800d00ce000c00680170152371c2948db10052499c2039315178e2f246ea803d013a1b7ca6c8dd9081e51fc6de861900e502a60018029001a005c6ea8ddb081a0184665808918ba00ec8c9875b0ebe3a3436e8edd1d0a406c0fb8db102164f4c6de8667120a37641ef80a881130034001801700c2019e0618cca80c3000c014800d002e4d1c6ea4017802e01848f0808880c3031c03380170006046c0308529125e36ba030c003002e019c06380890236015c026802900c2036c0908e9701be53646d641219b520e040fd8237007213fc9fb91b08237316c62a852901be313a08ac3e10f9e12d2063c017011b0e6ca8181b281132fb4033c017008e40a40618017262a13fc001806123c602240338dcd0fb236ba033c003292e54946d440618a52005a025c3e10a7e0e841c985c91cba41f200bc003002e012c033806118a649e404640678052000c0258dc1002e029c6e280c70186) (q (ReplayFast.packedGroup 6 0x3a442d180110d8e53641d84143849e01d40a185290ad9093e12782610a520f02130c0c311c2152a127c549072a093c0a6854906c601d404990fb097609847d384bd0f5a4f5c20e424f849e174c06183950a9615241e0804d070207ec01c8714872b4d141e0424fa1f614a425d807501863e9c3d687b10eb2407c30391930bc1043e9a684c080eb0e540618099021e093c03a855f0ba64af42c98465269a178203ac099021e093c1ca8397008a247c03a9443077d0e5e29492bd072e13042e98465269a181a1cbd4450ba600ec95e839f09863f4482186d5072e0df21cfc03b0ba60e7c3d7875727660dd432f840709d64d221cfc3550e523d3a1cbc7af0eae4ecc5328374849f026408783950186011c1db85d3022214a41d9803b049e165c1e9805d1fa2410c36a86d30db2100c3ab87611e620f7c24d90fb06ea19a42dc91350b5d093e0238099021e04442d383a121f616e41aa8993073e48fc1278f4110310e569a280c3072a238448f8466872b4d1402383b3007201341c085d303f613fc7d6436788ba0e5a05ec16b21f1011602283a1074e01d41f99345077d01d62e9856b00ba23842bc803b241e410c36a83b10f5e1d5c8c98375076e101c77e4045875a157c9a283a708cd006605e8367008a15041d680190a8e01d428785d306ad01160228641072a168402e91930ebe1b749078672872b02f41b383a107ba0e8c2a0839524b613e21d1c0450c8210341d1841f0032151c03a850f017a2724085867309c63a6c22680050ba21dea083c03b09c6041a1d1d3090a820da427c8395808a190400c8d9b0a8d0da61ee83a124b5076e4d0880d03b6159a00cc0bd00320d9e294851880cb121c3c38f8880330d9c27484f909b619cc022864100ca16841d0801886cf484c1b38519075203121b3c367063615021b3c0450c8219cc803882f0b410ce632f93f280eb0ce42a3857b008a19041b3851900ea16841ca849706d10e5605e83390a8e1cd42e6857b0a4616741f080450c0a207c339808506aa029c9dd43678a5202f21abc24b26f50ce62d380450c8202f412582392a2a150410583ad1aca19cc271893b0d762b1215ccae507ea2bda022c47f008a151c15c850f0af601d419c42b9817a14a428c847f008a151c1b182b90ae215048f1831b0dea19cc01285a109b613e49598604857311fc0228547057202c42d042b9817a14a428c803b08fe01142a386730572410c27c40bd86ce14641d185410756143c1d38ff109fe02f41ca84f906ae151c02284570b420f441b28ce087470e5427c83570a8e02f42d0842307b601744338b0a86af0e8c1ab864087470d9c48f851886af0f6c0d483670a3202f42d0839509f20f441b283570a62115c848850f0ae240dc1188114872b0d9ca6c851886d3019427c436787b601041b393a30a1d0d9e1ed8041017a0d9c2a38045205639343ae43678ce6168419c864100ca1034271902b09f21d6c24b8e8d090e181219cc57b07c2168433980690c0a0ae427c818109c2118c0b38123084649dc2e68541075a010c0ae86f314910ae637a80c4838f053c0764107a3261034088875f1d361b7420f920f00aa0e52007c00f27ad02f606283db017a0e8c1ee92950a7e151c083851906c60ae427c8457038d0ae61ee83db020e14641d192950a7e151c05e840d0ce6138c1d28605090e39343c6410787460f7494a853f0a8e010c814850f0452092c7fe40bd808a478c2a34065881a137422b83690cea108c048806306ea000433985c720ba1d9c0c4877f17f1018e21183d1081a137422b87550eb61d843bb877f1d1a171c1c389c5096e112c5fc8485000e018c03283390c7e17f415c92df06ce1cfc27785da8123115c4cb91fa803300643758540803319cc23f91e30b420dc4206842300322b7457280bd01220f1c90f808f0c3e2b9c2ce8ae30b16143a05ec40d15ba108c1e884db021603740718e9b14222b4c000814910ee02f2048d1e30b42108c206801911de010c22b899101220154a96818920b902461f0809104160f6c1bd857b126e143a00cc04309520d5c29884330032241ca4f842d05220a74150810711d648642fa91f100651bae206803b27b204442d088851d351b5e9c08b988da314ec1f542d1843e0b42296c8130c410b4616894611ac214b421b4621812a18820aace910e4e0552355c09f0dce1b348ab81a70f6a39bc74a84ff11b9000e0018a1a8c47000c311469580061a52288c0030a211a5e0018bb88d23000c975467f800651e233ec003171919e60018b8e8ceb000c5a2467380063262338c003187119be0018c3a8cd7000c6aa46698006343a32ac0031a9d193e0018d468c93000c69146418006328a31ec003171118c60018b828c3b000c6a8461b800634fa307c0031a11181e0018d0a8c0b000c64b4601800634522f0c003185117760018d0c8bb3000c68345d7800634422e6c003193916e60018d388b43000c650459b800630ca2cbc0031a9516560018c348b27000c617457d80062c222bcc0031a5115be0018b7c8adb000c693455f800630b22a6c00316fd152e0018c2a8a93000c68d4547800632a22a0c003182514c60018b468a37000c68945198006327a287c003194d13e60018ca489eb000c6ad44c780063492262c0031aad130e0018d368983000c69a44bb80063462248c0031a3d) (ReplayFast.packedGroup 6 0x74e4048c52835f152c05f8c17013a1b7c0bcd41700a6316c2b883a118aa3b4c6f28c58825704ac58b8b1320061832095c07318ae11740298c5b0cbe15c42a580bf182e3b0409580a10dce1b943da8e8d0b22122c27f840715020b92095c03f024b14a462940538a9615ec24c805302c605e409581250e6a3142092c54b017e305c039845505a62bac09286fb1cbe1b943c291ef18a641e429784070b3a197c249848b18ad04ae2a580bf02f2152c1f1857b00a6227404a81af078a0b9c0398499182e1a14628822505a62bac09589ca835f15ec2ce833906ad05e62bd81d30b3e16742a5886f18ae125c62c805302e20f8c44e8499162e2c4c34294fb017e400c29481e1182e4cfc62982f70c225502029c57b035e074c2cf854b10de315c24b849902f202fc10f8c1718a2052c029830d9ee2314a029cc570a96316423d8095162e2c4c02990fd207a101c62a90471096409c3c2886d0ae505e62bd81af03a6167c2ce80a5044a0c440bc886883a7152c24c847908f60c320d7c1af03a60d5e62c84ff0a9612642bd8b11162a2c4c15685230a42315c627804b18a63154020806306ed074e2a581d3044702fc60b41d380e615ec2ce868518a20b4c2a5849907c602541e281af210a11f420084cb1f96315c3e882e70b3e197c62c8099010a08944ff89ab150212b48928c52835f01cc2bd854b07c6025458983c30afe357c62b87c9017e08c460b8223035e027c0e986df0d0a502c62843398af6152c04a8d5f07c615fc186cb1716263afa17bcb11162a0e8462a826180c640b2120c2e504c208b412042e5a68e314a130c54b044614a48418c4e8483424462d422d8a9602fc60b8241045a315a120c24118a6152c127c3e309d63dca120c54b017e305c2e98c5907ae15ac1b1803f045a48a47878c570dbe197c39d845509d62f5a116cc5907ae15ac1168c53145a031a116cc590ba6115c1eb822d11763382116c36518aa0e6c47b4223826e3c6c06f4221a5823a3c97b41e59f6248a20e9d221093104a62458e430b21049e001804507fd043e1f6857e815f4b9417383450175029e6d981671af5029605f80028117011c64740038186029400183e1012615ec04583c3092e12443348e670b720d5409d881f05a6109c7ac408b814a000c04580af0805029604580a51cce0df420e80c3081e47840f58408814b000c24b80a50092399c25d8a55018615ec0498d5f07c2486c2bf832d06f611542a590291d7e152419c859c814b47840018497014e0f84049857b06f6115493c80c3009602942bc846707e6399c41e84c0814f399c28840a5a2f63df42af87890082416a001c08b00060e4427a833707be399c2de861b098e180409d80a508d25424262845d000645ec09340a58006131c733861b01260f7c2bf8337072208b484e90bd0252131433783d9107a1872045c003014a022c8f084688117029405390910116181c73388650981029e05290910a91029625480a5021e029c24880c3015d029e052810f014e030c25480af0b29029e73384a900f2029c0e9822100f2022c09d81e4814f12a404581811cce0f842bd91db238e16e4334835502ce029c51941d380f212a473381d3044302bc2dc41d381460f84733808b103e01e4254818103a60796057866883a7059c7b0410f8952000c26291c71cce074c0ad82210186186c26381810c020f6433783550276059c0fd89ad13b2268a052c003021e399c30d84c702920294093c0c30cdd043e08784dd0116030c2a5803b1cce12ec52a8fc0821f137c08780a51cce15ec1f084a90116060406188a70b260d542f08593103e0b4c5218a410d66173a087ce6701161442052c45722f5000e0878003024e0124052888f238e399c09b81e5044613fc1208239049e1a4403983c11f8a07ec386424f83ca08e40878003024e030c0248e67238e029409b82410b4e092c1aa830d03f607ac1db41e58006012405281371cce471c447810f03ca049a120c003024e043c8678137111e471c7338523044607960f284ba8447167c9e585a7049608e4535869105a607ac33441e5872a16e20dfc96d12d216b44b541558126025400c41278006030c0498e67111e471c02385e10b26169c1258239024e0b4c1e7806114d5043e00185a70126399c447824b23c24f0c2a484c10c0e4d54169840914d60f7c2bf82e48007030c001810f00824ae438f8759214e055400192b9075e15f438f8759021e01048158627008d055600192b91d221c9c38f87111dd606a411c810f0082028c2d3824b044607ec73c82590376055425d83e705ee0e844ef4155a78a000a087c0030446169c8f08467278613042a481551745000e05185a70496088411180450126043c8f08002821f08e42b683c106aa157c08783bf0742044455e8f6f1309043e2b683c10076410c0f583b1076e0f7c23588bf0665011608785d303ca093c08781b7008a030c0df84ff0a163a6423341bf91b2043a0a1c14909c635b2087c143049e01d4130810f037e0abc2bc81eb0ad906fe08782610ba6093c03a80c30ad6164c2af8f0b0482103a087c26100ea030c0878593037e1782087c261021e093c03a851106ae0e569e8860e86af093c0f58074821f09842e98143049e043c3034261a1f6174c12785a7008a0d5a0a1c24f00ea050c2e990fb008a3a6427f8e6f0f5a)))) (q (q (ReplayFast.packedGroup 6 0x31ec96086df25be070e63c818780e24b5a018c68d002232040188c7b0712119c0298c6d017e30740a2809f0dbe397c0028c7d2792310a018c46700a631b405f8c1d028a001463e801119022c9c591845709be088496089110cbe1b9463f91db1e6212649109379188611e423d928304490016233801119020014636803118f6028e1268651282e1a1c1c78ed28063119c0188c7f017e3074029801119020f8c96086e70dbe1a7c27486cd0ec215c405184d51c0e134c1e381c3083e1f242e48c79046214d410a80090719028e2338011190202fc60e80530252310c96086df0ec213a434f8163016e4a1c3e985cb000e107c29a9503179e0e3463c400585d200c463f80111902119c1f180a31886207c16980bf0456014c60e869f028a481c13990f313961b9c00281610d9a0c7c0598f2081470044640812908cd00c623380530022320404a843918f6138c0088c8108ce025421c8c7b017e30740298497188615ec1f1857f164e2c8c96086e51d1a440432f82228023119c12080110062011c04c814b030e31fc02992c10dca3cc40518c7d044224f432f82191885028e0c38c7f08ce014c018804725821b9474683e309c613a416e80a311fa310a0c3c031008e061c008c031008e119c05f8c1d045a31fc02992c10dce1ed473886cd0f7e1b7c0a382810cbe174c2b582d118da08e473b821711a23a54008835127ae31f42748a1f15621b0418e869315aa0aac2db422d8062011c23380bf183a014c0a38c6d0d0a08b2168c0530062138c023403188ce00c4120c0bf183900c61208031188509061688c6d048231fc2e9934d00a50b461208c7f0ad6014c0188c43240e1b7c16894d518f90b46029824118fe00c462181390502197c18b424188ce0f8c04a8b271646090463680530062310c09c908305a23182120c23900a600c40a2835518860904a0582d30e8a0c0432f80a28063119c1f1806900a62c9c01886e7013e02748ea8145006a318478e8c6d269609fc0b88947101e135c27990f6806300c463f85d300a61cb416b42e78d06028a16bd3ad0d1a31b2120c2d70482307216bc0bf08cd090612084eb008d09066218053048213a463e42418272136c1eb8167128a1c0c3c984b922324e1c4fa4219983a014c0188047028e31f40518031008e115c60e805307ae136c1168c6d04320d5496088ff0dce1b7c37286cd0eee3cc40d2843b0b5612dc00883b50b620852116c34b2106318210ccc1d11b631b2018c46707c62c9c59180308147014c8d68125074e028c5918b2708ce31e41f180bf183a0864023822d18fa138421191230062310a116c219008e04941d380a308ce2c9c591852d221508660298125074e028c23380bf183a0f8c8d68c7907a60d9404a8b27164611fc0a3821918fa15fc11185692582420c37386df18c21b3439d867b23ca1174167868b1885088e6af94008433138c23383e3012a2c9c59184232246310c10c856906f621642ce421988ae0d9439d801d0dbe00048df4125912606ba051c0530146011c97a805307e2028c02391ad024a02fc60f83d309c6103410c82230082308c8d78c15090e04f422e83670f0a47ec2d49062808310342718b0315fe018c048902b0292010460d834b1831088e20684e3183e049420f8223182a0b7461187ff22524b240484223881a138c1e98487027a0d9c3c285a928e908660238053024a02fc20684e3183e0f4c1b88af302f2032c10c8907101a3b4436283611071086657b91af102d05e60238053024a02fc60a813d0aea0d9a051c0a302f1074e9148bd70dc60f1c3ac87f50b3906be00180c482f30fdc44982d70189028eaa185a70146155c36281790be62184a7f849482f3147c28984ff2112127c251813721aa055409283e3082610da0abc97d12f610f44c0412580061502051d5430b3a52e42d283c7080e128c76780a31602204a029cb130a962c5c0298c5d022a049405f83f5182e090462b8683074e314c7678bd7080e4224a5c412b82ae0b82092c05318ba152c1f180bf07ee305c275824118ad04560298c5d01b608b462d40db80a631742a580bf182e090462b86210ad2036c629803f022a316c2e98f0f0cbe0b9208ac0db18a6152c05f8c1725fa152c0298c5d017e305c120925718ad036e0298c5d0a9602fc60b824118ae13941f18f7280a704ac60b812518a648a40928c53022a315c60b805318b6036c2b8854b0dbe04a462c92df05ee4a2c62a412987c611dc0bb8836824b045462b8c1700a6316c2b8854b0a523bfc6278c5523aa1b7c96f94d918b104562a583e3263a152c1f180db00d2160c58b8b1307ea147206dc54b017e036c6278c17007a04547608129013904560298c5b182e036c6278571162e2c4ca5186e70f6a1b3482682310252315c0928e6f0a160454629412980e6036c62781a900a6316c2b886e70d9a08641698c510dbe1a1c0bc412580a6316c06d8c4f024a27b4629412580e611740298c5b0ae2036c62794a30dce1b9474687b5007a4d9c2c583a70251036e06d8124825702fc2a540db825631442a5822300a6316c1b1807305a615c4575803f04e6028437386df0d9a036c2f2947b18ae058c568875318b104ae2a580bf182e04ac62b8ec10a520c32095c54b017e305c1f18095162e2c4c095803f03a504ae09581af00e50b9623584e517ad) (ReplayFast.packedGroup 6 0x1b2c10281172216197c140840701b64ddc07b81e118d6317c9d0875283c3036c203910b0cbe4ddc07b8041006207243d28c76839311ac1ef84e51e2a0e840fa8753049a194405b817d02f608aca8d85551f3609da08bc0db040a4cac1d380051d9e101c08f8fc309fe1b2c97a83a107be00c40458b2d16623194274869f019a18240e480fd23d2045c16286c283931a7c82a8e1b09a615447b581c8819b400c01080c9019a04047278a2503c20a0c2fc420581b64cac1d38005267a4bd4094808a83a7036c09b81470c523eac78d8594839b105c002411f8062010461280db29b200141b184e9039a325433892f5191a11ac3108e0f267a3fbc2b483a1189618a43818c87248a3b541e986e70dbe101c39d874b2216489c32f87d706aa047c18041cd81b601040188c250ce25364094800505a2312c314809b1daa1b942068f31191a1d4c0518163273e1f5a00ec0010039070e270805283031374515417f923e0012098c177275e3e84098416582ca0012082c0310032041406d415f9d9e00120a9c3c50e4502462758090811300c40624041806201041d08b950082057c01880c529da00141d083e90a7a150c921951900a6054c8d684db011205fc0b18fcf0be247440c0808b028e481451786e501ee3cc47468fc9251e068431d83510d7e197c34292f706f90606a22804082ff0b7ca8c84db1ff645241a1842f0bc6508407b8a2f09d6022a0afc3690081054e02091ad09d200c402083a100324a2c6139243083e014c0aa91ad09b60f74a768c23000a4c746108125081a0d8c1eb80310ad20f1c8528c15236e44ac8c0412587424a2c9219147099210048de8ffa80cf02541f1837a8083019c274804081130a94149829f054617b431694570ffa148c107404180ce13ac0208053212200140448c85286e320a044c067008200c4062805309b60d942c390cb1916011c04583d108461264767922908aa1ffc20584110dbe1b8c39d82b90ec21ddc3ac85d5070e12dca9e87c50c860a1a033c04100a604941d380050112019c97a8cab1905019e01880c5012a043c09283a7000a014c65581530af6126490e84970d4a357c31490d509fe3a042ce80670af60af4145853307d5019e34f80670d85054e865808a811304941d3800500620314020808901231a0c0e94089874e0014029808925ea320a044c3a7000a014c048808b16622cb4645857b0932022427084230ffe2be48ff8c4708f611e475f859d1d9e48a434284470dca512c6388f3105da0692048d0cb00a501060188019183e2c0c57f83e300a6054c61084e302be308c22b80911ee600142068063008240ac32f80012a561212048c15f02a642440188c1f012200120bcc917120e52620afc4e902aa00c400c810f00a6054c61084e307c62c045828f73000a10340af8c270af6126424b8d5f0446023c60a8ebf027a021450b415f8062307c0a9801907c63dcc00283d305ba05e20a9c031160200641568c2709d60b9a082c031026e04f478d8c14812300c4610840d09b6014c611804101221a140a48c1a81270f5c22b8575039a41ea018c0bf00a604142ca80310bc204f427180030ce2024c002840d22e21e243ac91730abe43ec37f8592812702fc0e183af0afa024c2828105017e165401885e108ba000c338805303860ebc207839d114e166c9d3836507a24f8a018c15f017e000c08285950ce2054c2af820500620ebc2be829a82bf02fc0828595000619c402981c30b260d543338049029a17fc065840f1d623cd429b4105817e070c1d7830d07ea00940c0824d0ea61a7c0af810502fe0d2436185510b95060605f8053081e138405f81c3061a0fd4012840f114e06042f08053200e166c09184230b26293402481590de5057e04983c3049a109c2c0815f05550c3605f941703850b5e11c82d686174ec48c943099962138c55d42f7a10615e2172cf190dce1ed473884ff0736428216bc33d06110b4601f803700610aae23583df1e2a3eac1fe8be484e750d4787424f807641a2120c1fb0f2108b6a1f8f1884330cec18582e0842f197c46641c383860114337421586f6357c23a8fe28387000c33840f781ee305405f85e081ef03dc10a8005038617841f18ed5042e4c746234217842a103400241c3842a00142f081c3188e02fc60a840d01ee3b520e1c215000a17840e18c4b074202fc1fa8c1501ee47bc76a86e5080e3cc49138c4106aa085c22284e1033a31240b182e50ea6197c1408c4c842f085400285e1017e305407b8ed5080e312c9138c4106aa47bc3728f310dce1d2c3658c3f21aa069408584470876086456d8839042d086662084ff1896305407b858b060a09c41158fbe842f210c1bc86b7221610ca0e1c5e10386085400280f721aa3b5427f840707ea52e210ac5e107c6085462383a71ee6536405f84db17a630544659254842b093c2f041c3817e3052052d08318cd004692a8c8a800b014c01880a5183a070c63d80111902119c24c857b000a31f45938b23028e085423c847b0442197ca004215802232042338031014a30740e18c7b093215ec0028c7d1886059c4a2879300964dfc63c41c380620044640846716460ab2018c467017e014c63f8c1d0ae2001463e8031188600446408467240e1b7c6f281c28063119c05f805318fe30742b8800518fa004464084670062)) (q (ReplayFast.packedGroup 6 0x1a40ea93430ad20b3c9588c6881b700741f1800f0146010406d8c91192a08e42ba891f000a0d8c9148ab90dbe31a4893804f020a312a06dc01d0082247c168809d01b6003c1f18571123e0014020801d05a2047c635804f020a31340518c930dbe3794a8f8c88823f27e400e40db801e02a42b88005023e174c06d411f800a141c2858041003a0b4423f85d300a60b5c468922924a20ac41aa86e70d9a39dc8f281ab10621c640ff40dba84e007601880410146308c1f18095001e036c00e8c21020a305408f822b18360b4c03084eb03862a1a08fc031001e00740088c20820b0c3c325401d8062010461285710146308c57f8b03001e041460f801d022f02a40024105830e034c0028031184e010461280a31846174c26e800f081a1f6a06dc0310082309401a804f00a230649d1800481a7003c054c051074e0dfa052c36301461b9c36f87b527ae3e9c1be40018062309c0a580a31926115c59e8b3f0736322417984dd000207b2031c37101460104018808b192631dc613845702960b440c0401189d6489a007c00f039a4bf400780310022309c0208c250ba6028c6118063183e241c211805309c20de2031c0a500c60012052c0a50f0600c40088c270146308c1eb8041184a15ac580801906c6449c60a83a107d2490c29a83fd085e246c14882a103d1029602081150ef200c40088c270146308c1eb800f008230942b5801907c6101c2708063000a0d8c0b78c19014a307c211844d214a042c60a806903aa4d2c32c8810814b00c42038041184a00446138063000a05bc60c83630146308c27083d70ad600640078413014a0e8492140a5809e028c0188c2316022c1400c8155083e0b7c21790a510920a449b84063882e003e008840701460104018808b00c600140528c25160a2c046118c2700a6137c1068c1b001e1e1424380a8801f02940188063000a004461384070116010461280530146308c26f820d18362c04582800f207602a614d8c14814b0044045804101520292063d2b70259029606380110116014c051840711fe029403185290009031e008808b080e028c02080c71925018e008808b080e028c020803100c6324c61380c791fe0452031c011011601040188063184a02a4051804100c63244008808b0062309401f840713e9018e063856b014600c40318c2307ae004404580a30062308c1b18407236d018e06385d3080e05bc008808b014600fc031927f0142319c1be86e7009e078a063c0110116028c0208031018e02a461140c787ae004404584570ad6101c0b783630062014c0a381491832306c027827f03bd02a60a3811480c70f5c2b5803f20d6031a008c0d3082e004202fc2930546083ca2b401180c6101c02980a901a6028c8c7852909b6036c5998b351916004463392c1028e117422d8459007a1b9c372805f26ce06a43668e8d0a0614248ab91f5091a176c11a874281b7028c0698053231e06cc483852900c6101c0548041006223fc6418c65084600f48ea82290dce4d9c0d48aab0d9a455c2c58255155a1ae454840d380c6101c0af40a98146010464888ff1919018e0518031184602a4610845700823094031800516022c1420384dd0a5206cc60f890700a60d941e88423045215c4555935b2376041460d858b182a186455440a9839a018e018801907c6028c6118b01160a010461283630152018c61084eb01a6014c60f890709c20f44211841908263d6c0348067182a124c852858915f502a601880a91842018e0188041184a028c6118aff160600642b8801d030e307a00ec063003a40aa054c0310146308c02984e1006200641f180a318462c04582815501a6307c483842315ee123c7c9858300cd028e01883df022e055400c8b05160202a4610846b01b607447c98031022e02a461080db09ca00640208e0f0146194434f822b0aa21b0c7b788b481b700c408b8c270472047c09485d30032036c0548c210c4215a45808b05267a013c60a934d18360574336827f066613cc27d81dd0cbe07dc2b2858e82ff177ca4a41298062045c0548c2102fe00c408b811f18324d14613410588ba44fc24340a98252068401881170032047c054866718364a2460a80db09c6078424387890eb213a4082847f07be536450f800501ce45cc56a888d15fa18e4406921f03a61342094c1a10062045c00c811f0152199c60d9289182a036c27181e1090e1e34366845d09d2174c0948c27016e05ec8038ed10fa5068601881170032047c054866718364a2460a80db09c60784243878f0e161e34366845d09d204143ed85d30252162c6138163016e2bc4a8181a10ab6184a0f0c40d29b20012054c031022e036c054835518360d4427484e3020a047c00c9289182a1174244878d0f6a1b340f08c270d3e540c36193bf0aba04a412a8257016e29720f0d211023d02a606d84e909c6045c082803100820784054822b13a9078606d84e3022e041408f803100324a2460a845d09121e343c787b50d9a1c2c0d08163277e04a606d84e909c6045c0828031023e0f7c2e98c270d3e463c26a8005078e47f42b88f910f9102a606d84e308fe00c408b8019023e058409480a90ba6309a0e9c16322d102a601881170032047c06d92892962306c16780a8822f00c4062932b074e0014767840703a6047c91486e51e621b9c3a58fc309fe) (q (ReplayFast.packedGroup 6 0x1c92026c041003205540228049009a14a40548381078215341ec856f082a106c28a84e307c2030c1ce84b51eb6054c00083bf0d361a6432d865d08f604341d894b50bb10136026806d818600f2026c0c3000201342a483c121f60abc25d93f500e50136061800109c60444026806d21f615e4206919300763a6c3af841f0dba00ec9078fd100aa249c1df406d898215b48c982af0eb614449ce860e809b138c0a186ff0af20abc3034041808201340028371008201bc20e84dd083a115c1c5832d262a499c203847f24a619fc30c80de80834bd404c92c10dce1b7c3da87bf0d9a01b4327857100824cac20492df07e602c423480d3a5720f5c478404187420eb402083f280db4b043728e8d0dce1b3427192f5114a01b433c867d0a5202a429283d5080e105495c88ff090e0f941ff83b90a3501b627f92c10dce14a4054840711fe034c036411383ee042c27f84072751043622a845708ba0dec04b85d68213044c0c787a7032e06644b140f7883e108c98483f281d7000c022864e80eb000c26280750cd5036e1d684eb035902d62e98037013a1b9c39680630dca3cc41aa8e93028a3e340fe823d0d9205a4086819c814b0db41c983e70a92098420e40a38186006204fc25114cd011e02384c48117446c9074087a9b2021a044c56b04e5021e00e81af010e01140624087807a007433580c50002193c324803b07be4c741d086551fa21b5438e83df02b60ccc34387d70c964fb428d406fa9b21522036c3b129b215e2034c14703e5018e11d81f904b5014e47f8407015101369a38548808349b4000403d818a007401e8003008a0134000852907020f5427f803903f64a6201ec03d003a011400180010c9e19248c981eb0ebe1f5c36e92a71ef207ec1ea403d80060074022800102b21f5c3248049007a193c08892a90e061c143878eeb0a520e041ea84ff007207ec970403d803a01140018649000205640f587d6803b001400c800307ca003c2628391066e000402484c709c6044400e803d254e0f6401c8e8508d202a41c0840709fe18649b386010f1a121a01ec4c7022213141f2861b03d6242423494d909e90076263800307ca04dc34a815908ba186c33383551f79003e002801900060f9400091c7001e186c10e83d91d0a247c234400f800200140aa8019003a18741ee800f08d2131c1aa82e902b6000c1f281111d0a0f6423286010063018409d82d312ae3dbc9dd401d80060f9400784690076131c1aa815b070a459c1ec84650c0204ec27581112086021c27a816307be3eac23584d1264e0802007c4c702b64b4c86e84170c0218747d5812309e9001604c80c480030224036808b003a014c00780a9000a2004007803101160074029814700d202a4002836300da018c00080a328560294090403180da022c00e80f700a6051c04f86df0dce003c02080312686053c114881b00de08844eb85890b1602d49eb8c6b007a047a05ac01d011603dc0298147013e1b7c007934300de08840368031008208a40a784df13aa275c2c492df0b160fd437380b501a700f49b340b5a516318a037c08b003a014c0a3809f0dce028c06d8c6680db022c00e80f700a6051c00780a3008200c464884df00da4d0c0a782291bc501b604580f700a6028c0208c9109be00740a3809f0dca3cc437386cd01960254018822b0fae0d547aa816300da02d40698033034e01bc73b8c9480df00c4020822b0fae01b405a92d700dd034e02087d7011600740518c91009e01440b28c6880df00c4020822b0fae01b405a80f700a6022c00e8147013e1b9479880a31922137c0d2810b0dce1d2c0658069001e03ac077827105fe0b3c8ad847900de4d64084406f848609140698053011600740a3809f0dca3cc405180411922137c0d2803104562ce488f93fb086a0b04220406d81ee034c029808b003a051c04f86e51e62028c0208c9109be069408584570dce1d2c37486df01960f8c0078ffb0176321c00a806f00da4b7c50980ef0ad2325413882ff0fa208449fd8a6c81a7007404580a300822cec7818b370ae22ca496f86df25820452052c0a306fa0f440c38c6e80c70074045804101a6001416880a5014100060458069001e31dc031800500a200041bf40f7803a022c411800f00a603dc08b808b0436007206dc0a30082324400e803d26d2036c002408b80d2007400780a300823234645808b0ae2034c00282d102521b9c36f936918ca014c096934301ee37940c38c82825b01a40188041001e2cc404580d3191a001409486e7003a0b449b48c6500a607d43728f310146322ca258c7106aa04b4146827b0e9e042c27081a4825b01a40188041165a2cc404580d3191a001409486e7003a0b449b48c6500a61b7c72f80a3191631c49e48c4706aa08ac0fa804f0d9a0d8c2b883e31f9204b49b68c8307a21cec22a901722b63e8419d8a9b096228ca096cfc9054e3b9c0368231271e211a094c01d01a648a4002411f8f6a39c49b18c6a81b7003c9b384ff1ecd01a6034800f002101a6020811507c6025400790d900c200c4020822b003a01a406d80a30c5203dc04f86e70dbe1b343a58e5f09d615c4082837d1bca401c637410585a61e9443e947b0cbe3f749a740698082028c648801d001e247c002805324521b9c36680691896219400887d680d301041f1800f0c96) (ReplayFast.packedGroup 6 0x7e84693cd24550076001809900f2374c7e184ff24521b8c3ac8eeb0dbe397c37386cd1d0a36ac01f807307de00647c293ab063e36da00cc005009e08ac514827f041207142e180ec801f0264039800d0002430427f8085000615ec0068001218213fc2ce865f1d023b3c203803f07de48a437386df0d9a397c7888dab009e087c6db8303063e09c448a400d8182000a002c095000700140018019001a007c00e800f0626107437a93470921003e00e8005003e000c007803d0206100a007c01d000a00341d69091001e000c00c90cb0049007625480052122003c1c280030032007405290cb004e181c458937f128a1e4a013c0052122007400780030032007c2548385014a432c318814707c215ec90d809706f611e423d8ebf2442197c110401d807a003c21183d1000a003400f831b09b615ec1f09091000600641d9849123fe007433487630f26025c428837b0a6a1154a8e8026807b0034402801f800a000c00c801f008200f404884c48083003403c8041001a0eb403c847f023a011c254800d075a010c002800f070a108c57286330866527c483951905220a740bc84eb2972156490c4047801a0eb40238e0f09ea036c20e4047801a01e4020c047007b007c0028003268e006200fc00d075a0014848801f004b4cac204401f800a4244006862300f2152400f80db008d007e00290910a92000c00c800d0c46051c17b800521220034311800f06ca000c00c852304164f0c34e809309810076002800300321b84914401387a2108c3b087770e662142007c013000a003c2bd804b25ae007c7f44013800a42441f98003003202449a38596801f00140018019001e004c2cb803d060e0eb401f840d07ce4cac36b844e8027003c0028003018a004c00283a12656000c00c8079008e092c00e8025098e10744679228804b4a5c29e8543074201ac3e6800526564c24a8c83dd238646b426d80030032051c90286e70dca1b347988025034e06d46b2820b13921aec35786b500de042c2ce819f0ad2058c80c834e804b4c2416f806b000a010c1ee800300320f2c08682170b39007694b854300d60014001801909fe148c934888101be1f7a009c005074246b426d90910766152401e806b000a424401e8043000600640a3846927860d6484184c10cf615e2007d445000a000c30e83e701b60312006c1af000b001448f800f000a0034335801300024c5427f85292a4a0eda009c00d003a004c2cb800f0cd61314172800480270034007801311f2100a00ec00d09220f8400680130806003c1b98399000a385427081110b2e0e6c80884150836548c7ad8545048e19a409c8167044d004e006800f000a12440098001006e00741cd90f10b2d00760099503010d004e006800500f20ea4020400f801a003c00c839906e6001403a81550a0a0064006800f00ea0dcc0028051002606e423c812e8027003400c800f0922001403a80c30002100c270866902ce118c93b89790b2d003e48f800580920014009801901d6056c0618549001e000406880250776102430388b107e61384a714013800a012404c80c50a92004c06d8468802715241d680250dea181c204920701ee004a002c005009220140268005009201e400e803f001a13ac50c8d3d075a0ef491486df0eee01b405180db023a022432440a3898e1874300937f09e901de1b783cd094101be02184cc80db13ac78e81d50d1a3e541a2941c809b00144448048808b174c0444005800a0122018d35700e50016002801d8032030c000803b0062021c00e80ab008a049c82194450ca900c600c80c30002056c06880250062107432480730776118c3d483e68063006401280d10186056c0aa83bb000200ec018804d1d0a0ffc8218654809b0efc82183b080630004026811107c243ec036837d06aa00c2036d04310ca130a026c5d720861772024c00d076619ac0248001009a100c036801909223a1427083b721f616e405682670cd101b6006866b06c60e0c31e8f1921823b3c36f86e30d961404283840708161d8477583b7215a165c03684c50ad61184893879f0cd24d0c2dc80b5092101b600692d700aa483c248404d801a0ecc33580490002021c74283b7000a0f7c0aa801921f6126c21384ae8093003433583b300f20eb402380c323c600642cb92290d963f0c36f83b709fe1d8410585630a6a214420180790083540c02340138dbe1ddc270940f282e11a2006c0410032030c00680130c9e14a41ea86790cfa12d402080190c920554000803d073a1a6432a917f07fd004e0208019001a192400983d521f61f5c02481eb0001012602080a28027010400c800d0c92004c00bc1fb061500360208019009a01bc00680170a910036037800d0099005e742801381860002006c041003201b40db804902aa030c00983a1209239b400684ab002e4cac21740138162138c061807700023a1401c811103f60fcc30383651fa2017422e813d0daa14ac2b881a9002502c606180011d0a0fcc8bf840880df0134020801902aa01b4054841b082a01241c083a7036e0f84061800100be01bc19681fb096a0e747ad82150d360f9c20e89070b92108c2a78a6280df030c0008111231e136c0db83a700be0f8402483810a2a02a420d8415080e01bc05894df096a054c7ad85ea8163136c0ac814d1c320194307406f8292))))) (q (q (q (ReplayFast.packedGroup 6 0x504400f40a1846202ea046c5810da101de01d8f191d9e1b7c37187611dd64c0a036c00d00d9017e14c951a80a722942908529074e017c006800109fe02840548037237e1b7c37287771e62044493684e32552395c0298bd91be61f5c046812729b237fc20f8dfb281e03fc6bb4053801a000445284ff0152017c0888e570a52225c0298077011a53646fe4077801a000445284ff0152028402f81111cae49b429494d91be1014e05480a100a6017a002c00500ed0336002865a80070334001412580060014092406780ce000a057c0af000504c60988002837b001411141b98c42000a0d9c1c90005043e002810f000506be16e8002835b001416541ab800a0c520d4c31f0005069ea59800280c3001403041a196be000a0c7c9190005061e00282888303252c001417d9052000a0bdc00510b505e6156800282ef19440014173800a154a0b8c277000502e605c800282df00142864169800a12920b2c0051f25057e00284ec82b73b9c0014159800a357a0aac9e9000503ee00280fa82a7224c001414da35e000a0a1c3e9000504be95a8002825b52c4001412b83ea000a094c0050ae5049e92180028247300c00141219e06000a08fced7000504767fd8002822f00141fd4115800a0f32086c0050791040e00283c48203473400140bb8176000a07bc3ef000503ae002837a8067001401940df82ee000a06dc17d0005031e0bd8002816702cc00140b7816e000a05fc3ed000502f61f1800280e301c400140a98142017c0068001017a229427f80a9080e138c08881fb1ef24a8c36a86d90e0a1c3c3bf92a908a621dc0de40bd8006028401288a50a4214a41d3805f19ae138ca6c8cd508ae02f477f83e919b214d415b40bd804a14a466a805f001a00040888cd10152101c50740a1804a14a41d380a1017a3be466940bd8006028401283a700be003400088a503f602f4054891f0222536467c917f19e23bfc1f4924319fa153c75180c6817b028401288a50a420e9c77c8cfa81432294290852900be003400084ff006e02f4054891f1bee301c60481fb022202fc8fc80a10d121f5a05fc6e726be1b8a05ec003074e14a400680bf2516000478c86e31dd600dc452805f09fe247c05e80d19fa237ba05fc00d0002229427f88970a52017c48f8df9017b044472b405f874e000c05e800d0002017c05f88a509fe14a49458cbd198600e40fd805d1ce636e205ec003017e0034000805f1996229427f85290a4232f405e8cc880f316cc1af828b1eb5017e001805f114a0e9c29485211b5e01e4945909b1b9901e6452852100be14a46d781fb006e13fc94c8dda80bf00dc45284ff1e32225c373852900be4d9c6d8405f80060e9c2948f190dbe1d8403c928b00be036c5d28da9215a03446d640db914a3c64373803711f503460e884b4818f174c4b540c5a292024a061c003016e07c406340c1a21e387205accc527b23302055ccf31966330c0b380aa8163000c5af8b6916b24f645b340ad99b60df466f93d919b902ae0558cb2810712a4660816709be020a055ccc319e245a467340a59bca449c67b40a38522441204bc0050d4e194c3f84095868e21a445085df23a1024e0018291053a05c4773408984f2071a043c03701424704142408591460bec17e82f5159d01d626e845700e9020e67594a719cd01d601b925e80df095c041901480170144005406d82220002028c1870005002e001800b048a11dc0bb83ed00a2040409a928905c101460028003001611dc0bb83ed07f61362005c00302ee0fb405d8021296602fc8378051092e0864035813104560fd4005406ba512000a028c005000611dc4f4817707da139479083c3235e1ef41fd858120de04ac155404986b63c02013c4a908fe01040138048809b1a3c1a5404980761394039846b17ae1a3c9148ecf1fde1b9c36f84070daa1d8c3668e5f1f5604dc024804b89ca46b2024c0491b9e36f4a3e9302809305d47ec8db48083003c0208003004a0124203804b02ba0ccc32f80c1000200ec4158ccb1c963322025cecf197d012600186210ad2442c9bb8fab0cbe36f465f87d7026e00fc0b94047800a17c415a4041800a000c03983ed001e0ba40308041003f007c0014041800600ec16982e90092197c0208137027e011c7d54049800600ec272846b22162f5c023c407017e332ca1891e48083000c02080bf04550106001800509ca0fb454389cb15062a341d083c526760ad4542843108861aa4545400f800a000c1f7800f003210e423580270786139400681d10ad2160478a8001007602fc5a68cc9200e484c6619167197a3e4c336910b0cbe4f6c27f81c8804f001403992290dc63bac36f87611cbe1b9c366882b001a0004272803f0872401c76784071f5604dc01392091b9a51ec9814027800a000c04c882b00e61394909800d0002430427f92290dbe397c37386cd08723a143a981c902c617946d2401d880e4dda00cc00307de007404c803f00e6030400092290dce1b7c37187130d9a397c7758759004e375c9b28dad1d9e430420384ff007a057400c93aa807b000c04c837d04563e1418f402780062f0c1564025817e000a00ec003017e331a007c003001e02fc662400f8006003c00e801f8182000200ec0031ba6026474292291b561b8c7e18ecf1dd613fc203801d02c209fc00f81871b91) (ReplayFast.packedGroup 6 0x107c02b8cb5028614f408880b1010a02dc09b81a50e061c143ab8eeb0efa3de422881f70c6a4fe205bccfd16c6007c04a80c7107200bc51380b71329031e05e898b1c8a10042f74085824e0b7c67e814316c6007c05e814f0186025406289950472020e0fa8abc80cb007c023805319d22d845b28cf90076410c678805119fa0e84093841f00ae32d40a185430a7a0b7c5b1811106a20d5466f814f018602540be899504720b2449d40578222059ca0787950f363bac3be870b241e3de448084510346016402d81fd08220d4c3f1404b80a633ac674801f009632c4041806500a20f5c677404b8096101c0298ceb19d2007c08880bf00a233bc02b83d7010902fe6758ce919ce42b48bf8767199e3cc49a192a9015902161d0811d024e058c20f94d080cb0444029808302ce0e84a68841f024d015e05b805319d6012c2038ce9003e02c406580570e021d84856812519cd015e06580b700a633bc00f8111017a4aa466d814f268621a40618ccf05b60d1c0fd8f65018a07b48a281be8097014c6758ce9008e007c08880bd141e339c038904700ca1e3c658870b01964aa40cf8cdb02c60e84028814f0176030c0a1404789c6138467c402d800a04b4002802d09d204c2019c97f12ea095c4b3402d800a037c7d08f20800b007c01680050066011c0f9811100a6058439b8cb519be33a41aa85af00761c147758fd119e20e844ad802f1411011e01680050066058439b80bf09b6138c66f8355008e0cec1af82c3057600bc1638184808f394450480cd0d8641842ae88aa806739440298737198a32fc0398cc10406117402b91fd0cbe54fc26d8cc9021e3e5c360400580a600b40b08737000a00cc4ab8111198a01cc660820308ba10348fe89fd087e11244ff880d140900ce016805302c21cdc002802f13f600cc8a280c71356011c0c984e91401011e0b08737198a32fc0398cc1081a015c4fe80e3010900ce02981610e6e0b3415f8a0513e600cc6628cbf00e6330417c805680670d5443b402f907207d2016c00508d6007c27281b9030200b40178111006603749e58047102608ac4b9404796aa21841aa89868067007c01781110372139400280bf2216040c02580470b3200ca023c005003e00bc08884e5008d012e1718e511e41011e05f822b00c200ce4b98a87150a07fc8a28443059a2a2a017c46b09ca06040dc805308fe12a45a68cc1102a0102016c46b003e13940c081b900a611fc2548fab005a04445a68cc110260102016cfab03720014016802f264e03540708071006604bc27d81d2805f06e49e5800503a21394029846b08fe12a44c48957130e066498f8041198100b67d5841309ca43fc2358181037204040e48683218a415435680d901662f9427d822b022a25ca002c02f08d613940c08005005a0a4414c829d054205c40f0811722910016017846b09ca06040dc805303d604040e48653000a011c88583330c2a039c06b80e50826012c1678a5b045629fc5aa87d70bf24dac05981291999012e4098b5505a62d22023c46b09ca1aa40e44005805e13940028053003e07ac0258683008d03661348b4d16aa2d245b58b6f0276174c1754047808e296a025c4e50d89011e23f84a9045601040888156805b00bc272802d008e442c8d68ed0808f00bc00f805314b6001427281eb08fe12a4023849d0d0608ac020811112fa25d40cc8952808f13940dc8a030b3222d2016c02d22161a0ca2281cd1e5215440bb8046805b5114768401b902a06e2002c02f08d613940c081b9003e07ac02581ad03fe451431b828b051e0afc166801b248217d400280b30ea620542c2400589ca07fc7688fab01b2442c0dc846b017e00140d5802d272205fa016c16f0b32076200dc46b09ca06040dc81010166001427d81b5102a13942358005003600b40c0817f1f6a0594293817a83ff031c07e81008097012c017417f837213ec136846b09ca060405f817f008e16140af864d01ba442a0f5c01f005e218410081ff03d60b0c1af933706823c820ffc4e708d64fbc15d86ad03fd080616386b103ff4cdc79041eb805e06e42d98815005e20e40fa81d10372014c27385b303d6013c7da84f3039a149c1d081ad1f72239a0f5c4e708fe12a411788b5093a296c0208111130225c4aa9898283a3139c7d590ff08261ab470783a103a10616088895f12a2255430181fb030a1b3a017c01f03fe014c39b8a5b03d600ba0ffccb505a6337a0fac2c5228900be0178cbe83e71cdc0b0805309c6007c08881eb19b60d54274895d2656185c50541eb83d645ec22e8cae83e345ec00f41df8ae20f4c0ef41ed851e0a34124404382ba18342534001808600020f4c1370d5503de2418480802703dc00941dba2be076a032c4dd00c9078e2b5823682cb03dc0b240958c5e02520f0c0bf0b89074e27282aa83a302f421840c585320312042c65f010906b605f81ac81270a64049408f8926023a0e6c0bd2639072605f84ce830302fc78a401780a60602006c00d000200ec01280bd002e464c3af86dd1fa233440e3c3a1020d070e6588cc1027a191a0dbc0bd035d04d60a780c2824b04741d0814303e204941e38343026903fe0068025000203fc054805319ce33c400b8cc281ff02a40128cc300a602a40128ce716ba06dc006800103f63a147bc8cf50daa05e438e88c48153)) (q (ReplayFast.packedGroup 6 0xa4c14880bd00c200940008053003e03a40768a790176101c20c841320ea0df41248f5b01d6123c08489d300822522033c0a3051a0a4405e8061003e18dc7a082bf059a29e4033809f03f6095c53d888d152d027e52c887714a5019e54a89d714722a240c58118806300c4007403981f24512014cce7199e33bc02e803925721c6c7ce401980021a0c00c862d09d600a40e6403f81f618da014c5570b3a204c5bd401b80a600d46604019817a00040bc84eb0d06550c49086bd0036025a007c099001e005400f400f89d611fc0008bc50032375c0148073001e376404f806708de11b401f88031a0a36b201fc47f09d600646eb8029001e3764039803f1191027e01f83c717ae1a3c464402988e21a0c5eb4019978a13ac00080bd013e00a400c409f89d600fc6ec801f1e32011436f84551c0a46b46e54031a4521b9c3da85d32766197c2b58ecf080e1b7c1b19127006101fe00f8099002a48a436f876100fe024e6ea80919ba2023e02892c680ff007c04c801524521b8c77586df1cbe1b9c3668ecf080e3f0c27f86cb0b0e13ac0218fd503f201fc6ec9513003101fe3b08fc31d9e182c1b1807f07a247cc938873b07f2078a021c1cd074213ac01f8099000202f434b8dcf1b52400c02195131b6a08ac0398f85035101fe767840708c6544c039405f89d63312026cf5b00cd01067678035802a331c0198cc300ba00d466580411992017c2e387630ed21c7436e804d1b7232f2026c04d02ea32fa02fc0331986005466380530169010600a8cc70066330c02980b5006a332c0198cc30ad6005466383d100ba108c103824f00e6101c9374035806a332400a8cc70066330c029857126d632f41e8805d084602d4103824f00e6101c9a18388806b00cc6618015198e00040298179016900ce02883a1199600546638d9b039a331200ac4e9002a00cc8d68cc2806700cc00a84a900ba00d4016867b197a222c73c800f0daa1e746654035806601cc00a803b199200d40208ccb0ae2023c0168e85197a017401d93c70daa01fc91581f700bd023e27f93db0cbe540c34f918280bf042c34f827f116e076418c83210d81010622e8e85197a017401d836307a638148e786d30eaa32fc03f922b06ea044c1bb4035895201046624033802a009e035802c802b06dc0a98ecf004e48a43718eeb0dbe1d84254803b081a003c6ea8fd907423722000c0530002009400f803302aa00545d88027169900560198155000211ac00a801f02a6009402983a100be0404059810d006a023c048802d009e53fc5a88e8516d5024601a81111fde504436a8fd1009e2f42047cb5717d62e6c7e88139221100ce000801502a6023c1d085570aba014c012801f05160a648a2829504d60754a788183012208a4049815d06be00cc0888bb1169a2edc8478ba481270a54145826b04d2024c1af8a7902122eaa049c68704c90246a5b90850d0608941e394fc811f000400a8025003e0a2c14c91450be60a54135826904de02f4047835106be1a1c6b18495030605740748af504ca02ec11482310c4a13fc04881fb02d61cac12c4091800200940298b5101222f32047c015003e0a2c14c9145052a17dc36286570d8648b414580010532007c8a2829504d609a402980bd093a023c0ea80e9022e060c05d401589d6000602994f7000204dc012801f002a024c04f80ab16ae2fbc01b89f509d22fca055c28b0532451476a898f02222d3204fc015003e0094000813700a653dc04f8ed505160a648a294f717de2ec408889f081270054145801f053245140128001026e014ca7b83f5013e3b545d880ab0125027e1458299228a027c5a680938222266200ac01f004a014c04983a102a6014c012801f01260a2c14b8299228a09bca7b826901de005414a85f7017a0fd409381432a323f3c25f80bb00ce1704124409385160a648a2826f29ee09a4077804f012610345ab8bb124da2faa055c09f1daa2fbc2718bb0813f2d8c2718b4c81272d8c5ea81ef1779000602994f705160a64134826f01da03c48a28000811300ec8fe408588ba04f40f8407b819a02ba011c191135221dc4da4021821600ec010801500aa3e0c01181f709fe03c403d8407039e1b52041c0fd00cb0b348a2404b9276012c04f8ad68097094c12a8a5e808f007c029811100ae011c1aa804b010602b400691930cf61d743af86cd0dba483c9158f790012295c67a404b80a6021402581c3008e0214025813706aa014c66d8351003e02c4032408580ae007c05e81c680cb032c0298b57017a0e840288127028633bc0618543012605f483a80890c6e08e449d4047808e01941d08126808f015c023801f0222014c058808306c600ec206800d23263a6c02787550eb61d7c3158f310dba068c0d2920f24563de40b180f5026e015402d80ab19e62d6c5ae81fd0196405c22b816d084212cc094933f0e761cfc2fd85768107011c00f811100a633ac0258ce70386283c20380be80cb015c023801f0222014c0328433293e1ffc894890701060fd44cc840d009602fc0e1408380ae007c08880531316263c41c840d28b2070c025406585be546402b801f00a602c405e83a100a2050c0838cef0a86012c09b81490386336c06180c502fa08e483a80830111015e032801f008e014c6748b6116ca33e401d904319e2014467e83a1024e) (q (ReplayFast.packedGroup 6 0x3f44700400f800a05440078053004a007c00d80191b8a3c643718eeb0dbe1d841018005026e01cca228dbf00ba42b47ea90971b8607dc6d381b908d613940ae85691b660044129940a8023013c00f8f190dce1ed400c858d1e1e13fc32f93ef1f69003e0088073003e00ec0028137017a00640078071005e009400d809b0dce1b7c3668e5f02ba06a43eb402f803e00bc018c025003500be0078031000a04dc00f803b01361b7c72f86e70d9a01c40088073017a05740d48066801f007c01d8005026e0064012801b0136003c76a90d50dce1b7c371840709fe1b3472f87611dd600bc365803100861d84856801e805f007c00c90ad1b99001e01d920f1fa2001c6f892591ae1008e29e81428043028c01c401d9b1e3ddc7164005800a004634680b8800b009400f8019000a08a4115827f009e008c00d802f0076004400e80210b7632cc8218cb68023009400f85e9034200448218b68803b007c0128023005e00ec1b1801b022200640028229009e08ac13f801d004216ec026803f0ae21d543af80a50dba48ac679404d804a007c00d8019015a410c67a403f803e00ec027827f06ea0ddc20384ff246250b401f8a28805f00940118019000a08ac11480531962014c012804f04fe00bc0108ce6805f007c00d805300ba16ec9668cea8047007c78c8019004a0014114822b0046007c01b80530dc63bac0178bb51fa2005a017c02500320014114822b04fe007c01b86e31dd600bc0268af500f201fc0fb85170d4101fe3718eeb005e00640128005045608a413f801f006e013407480bd00f62bd406486e70e5a1a1c05e8333064a0d44aa380a104b101e605e800100fd01360128019000a08a4027801f009a01e404b81c5007d025e0128019000a08a4027822b04fe000405e81dd036201fe275818680f30a941499144809b042c0128019000a08a400f81cb1eae0452017c019004a0014114822b003e013c6b0827f000202f40b49231285a03c407d803f228a1a8414994188047013c13f8ecf2452101c3719231285a03c43ac803f2a7a13fc3504021874201e437b8126803b400c0278d6104fe000405e860d003a00840b49231285a506401f81dc8043000420c848f0099007600080bd030e129a008c00108d613940c0866c800b511400e8023000a009402980110042273c1fa89d509c200bc2dd8cea805f0094056801f012e3a142dd8cd480430074011801f004a00440888953000a014c05e8ce7015609fc010807b0d0e0ca2008c01f003a008c0028053006e405437186e51dd63cc47e880111b0e3dd42dd8e1e80233b3c2038010803b008c002801f005e511400e813924521b8c775803b1e223f4403f8d70803b007ca22802f0076008c00280250222027c055904324561b543ab80ad1d0a0dd400e8cd4815b00642dd8cfe815703fc668409f803e00bc01294450076008c0028001017a006413f804f012e068467a93ab0eba1d7c0eb86dd19ee483c80180550c1a01ec1944097803e044401d8853245501fe46f922880f3048400080bd037213949bb818709ee01e2017c023000a16ec01740798742050a017c019004a014c00f802f1b1a32c46c58f191c2a1b9c6c387b50f7e1b3402880d31b1d00be0128053017a007c00c813919d633b40b3846309c249dc6738071005e0d4403d8687064d00be088802500a6068c384872d1e9e01446774023800a01cc2dd801f004a006c02982030032008c6e18dc50ae20274231876d0dce1b7c6df86cd00a2371ca8791268047007c012801b003248a437187590dbe1d8402982031e22003c9d58daf215a00c46d480511b61001600c802500a6007c0028023281200bc101801b00e6252404e813f002a1b7c1be8761215a00c46da806780a236f2017c0bd00c2007c03f84eb00f2019c017835f01b6027a03fc01f032a06640c584eb12fa00e451b4079817a018400f84eb00ce00bc41c9547013d019e549818d032e28cc01c89748047001400f8023202a1b9c3a5806700f213ac7d5801f13aa1284253846d0cbe025c4e6807f1072551c1be842f13a5025e0cd819312a600e44d2407f939a0c1401780f280f302f4033801f0032001403089cb0046098c02980732412277427589d50942129c236865f05022744789865f050213ac00080bd08fe0bc40af86cb00fe400c5d34067803e001405e80611396008c029840700ce3b3c4ee406789d6275400c8025003e04444a9802f00723d440c989a48047009400d811112a6273c017803907ea27344d2819313a9001605e8061004a00040298293051e0a34011846b066600147d5865f0206101c0b2824900ce3b3ca6b89cb138e08e43e34067804a0014029801f003200544a48dc705023712011c28d051e0a4c05e8061004a0004029801f0146019c04b82bb05860b1c27580e901da02ec20384190826061c9ef807901d6124c80185610a7613f427f8023003626fc4a4889b1b65008e04f89531136008c4ea409f813e25cc4b092db12f9027e0c48197146d025e04f827d058209ec149828f05220a345578067014600640298097015604241fa84f08157009400f801b00e604fc456409785260a3c148828d155e028c05e837d0156092404b811d086628ec1fa8274815700643eb802500a6007c23f85a7115a13ac084801b12922eb45d4807e813f019c051828d051e) (ReplayFast.packedGroup 6 0x339c1b2823f03be33ba00bc0bd0079004e007801f23821b947468f310dce1efc396806902c649b400b803709c60184088800100a602f41a8801d01fe379c33d8e2100c6387c274806b1b0e44040a0865f0cc603dc360863b0d261a7c351815b1c4608c42e98013112d018e0a389f502ce101c9a18d86803b003c00f91c10dca3cc437387bf0e5a01a40b1926d002e0184000805306a2010408e80510742008c1188143024e14d42a182df00c6019c0368135003901b600285d3112e383412d84ff03ee07ec0ed85671bd6020c9d440679c5604cc7174063a3821b9479886e70d9a49b400b800100a619ec1a19149085e178c40e801d02664ae46f54061800a009400f8053001e006403083551c0649b40348e0102c601441d0812706d20df416f8125014d0186002800f004a006400f803b25ea018c254811f23de1b8c7758fd106aa07bc6f08e0b00a20182031c005001e007c012801925ea0d540f78de106fa018470a80511c150066002801880c3001400783551c2e0014012800f06aa337c027801f00a602f403081371afe047c06581a71c2a382c1d081270852289c26485ee80c30014012800f06aa337c00f803b022247bc76a90d500de1b7c37184ff0ec23bac7ec8f791c1607dc1d08567024e0136041899280871a141a8821f06564b6489940418742050c2a18127004600042128677008100fe0028046807b01ec191401380c615ac7ef85b704b60f4c120400f803e00c400f8053001e0d440098f190dce1b7c3da87bf0d9a1d843bb803d007e36fc856932b1b8500fe00280531b82049c0a1853500a2150c6e3803f1b8a484432f80411b8613741eb8e0d0462063a020c00109d210aca69403f80a619ec3e1403d803e014c0098f190dc61b9c3668713175e2ecc01b800f05d200f46d381fb212e50440b58009056606ec3f987310e720cbc1988212807b004c029801f1e321b8c77586e70f6a00dc00783a10cf636fc6e2805d1faa01f40fb825704a2042c027827f1cde07a427f88b6807300149638dd08027001400f92290dbe1d8404c8015001e004c84c8092802748a437187590dce1ed436f8099002a0d8c17480130ad6225c90885070a02464c0028bbb177e37441eb84610fd21cea009c00524521b9c36690991ba619ec021400f803e003c01e8025003648a437187590026464c01f4013800a007c008800f002600f4012801b09b601041eb803900ee3724022c07124521b9c366804527da39dc1548072808b001491486e70d9a010e95c8daa8083001401c8dd4807f0014a23403988ae00e201ec025000a014c6e0800f09d2370c0098dc7003e04cc00d4013800a003c26d8053003e004401e8dc109d2370c22b8025003624440438dc50dbe15ec00980511b7d00f600f800f09d2009400d92290dc61d648c98005003648a436f8761012100e601d808905f61e2a007c005003e014c05e80250036080c00780391b82021c6e386df0dc61d8477591ad1b7e01745858fd9215a01f421f8dc3028206bc0394039804a006c029820324523b3c36f86e30ec23bac3ac9193000a37547ec91ad1b91003e002801f004a006c01c801524521b7c3b0800f012100e60028351003e00f42bd8025003600e400080531b82021c36f876100a236fc8568dc30d3e056404681e70d8100f6012801b00a6004478c86e70dc61b943da8eeb1d1a00f401f8dc51f4e371c0298dc50cce009400d814b040601446df805d00ea19146e1800b00e500fe00880250036426401ec005004a006c78c86df0ec2014c6e98dc1005e374401e808f1ba900f60028f1906c62efc5dd86e70f7e1cb43da86e90dbe15ac90885d3112e0f5c23087750cbe1994031850108be1b043b786930f5616d403b8538807350a40028bc10d2e014c5da84e927b22f12008c01f004a001402980111b6500be0028053002a370200cc02d008d00466db800f881a0102003c053002a371a002d445000a0574003800f003e0094008803b000a04dc00c802f1fa2410c36a86e123de00b467f402f801e001c00c87d7003e0044012803b000a04dc05e8cf523de1b9c36f86e30d9a397c7758151241e365402a81a8800f00bc00c803f008600e4008800f003e001409b91ef0dc63bac3728f310dbe397c37386cd21aa13fc742803b017a05440268045007a001a01cc011001e007c002813723de1b947988ed5080e00e401284eb007600640dc846b221615a432f8f0500de06940ce844302c6101411586a90d5a2a5a022c01f000a04dc007802f007e004402191ef0dca3cc40a8804d21aa13fc742802509d600ec00c8d711b26073423580450366365a026cf751de20d546be4043805e00fc007801f000a04dc0088025005a05446798cb31eea1c0c38286f91dd64544881403f801e007c002813700220094275803b017a00647e890430daa1b8437c871d0e8e1d5c8f78375005a101c1be8151196e08ac0308104807301b40074011800a0574007801f0022001409b8053004a00b466d8ceb06aa3bc43808761288a42b46734011801e007c002813700a6006401b8011202a1b8c7758fd1288a3882017c15d00090046002815d003e3c643728f310dc63bac01b800f000a04dc0299445005e0d540888fd11de202a40d2819d1c3e379c26d81630ea6388c04085d303ee007c01b8099037211ac2b48010805f)))) (q (q (ReplayFast.packedGroup 6 0x14048ab91f50466094c19a82d50e821e7c4f0866105b1005e00683a1024e009400180010106004c78c86e70dc61b347758111241e3de4860800903ee13fc8ab856704a60132009c3a10286150c093803f00420062007c00d0ad6174c1d081430a86049c78c889713c21b9c27f865f0e5a015402b81f704620bbc08e8081069a0cfc00786c08023174c0444003804a0004024800d00ea3c6437380510e5a025403840018002009403294c300e900060088013004a0174000801700d100061c28013001a009400184e900760074011802d02223f4413f86d50db61b6402787571e620ddc1ba84ff080e075c03d869f000203c4077813700c6058c20284d308e6490200ed48d0025005ea5f8f1880070034742803b008648a43718eeb0005004e0088067004a0052008c02500220f4400980770069004e8718011804a23e403a400d802600440128031002e00748c9875f0dba3de40fb8019001a148c34e401d803a00c401f80192656043c342867b074202342bd8028801f003c7bd402980a600a204ac00f1e9d001600280530385000e00280d08003000405e80028127003c7de409180020782047c0530611023600081bc8117003c5ef4089801e2342043c0530405020e002812281030004998407f801e3f4a03dc00519f901e60028dd480eb00140298ce880e300140298e2880df0014600406d800a2ffa035c0531b8501a60028cf880cf00146e84065800a014c6e04063801e0672030c0531b8d017e0298cb080af003c12e4055801e097a025c0531b7d012600280531c39011e0028cf0808b00146e44043800a334a020c0531b4d00f60298cce8073014c6d9403780a633aa017c05319cd00ae0298cee804700145b3401d80a62d6200bc017004a014c002803519d1005e0298001000a005c02e802516ce33a4907803b0daa410c38e8cf9021e00b4342867b037a334c2bd87f8802f001400b802519e1005e00283a1235a009402f932b008d004600280530026005c00e81230022387402980051b8204441d08051004646b49958143024e38a426d8543005604740078001000a014c16f8e251b8204448a481ed27be0d0c21791450bc6258ca1081671b1100ae007800500a637040b181a3067a1c0a008c005001e0264015802f1b92374478c86e70dbe1cb43bb83a100a246b40938dd509b6107c1eb801104b2097c11885b117020472008c00500a237540fd8dab0cf60114008402b83de001400780bd0222070401b802b180237bc33d809d1c163b3c86086e70dc61b940a2841108161b347758f31033a179c90781630012015479d80ba80570014007811106c60e8402891ad2656050c26d8535005637e46fa8575067a08e41eb87030f7616fc85584b1034500ae1d08127083e46b426d81110a463c643718eeb0efa4bec7bc401da132005c007805317be36fc1d080512656371c0998dc2802f005c93680bd000a014c007801700ba00dc04c8013212e3c6436f86e30ec23bac7ea807d03ee042c84c8da70cf6148c2e38db31b86052c27481af02c2277401588b6802f014c00283850132530c6e0802f245250f401c4013800a004c01b8017003a00f46e981e51fa100f60099099002d0076002800f002600746e68bdf1c650076028801c8043000421580490081007600980171d9e10340028013002e3c643718eeb0dce1b3471f808b1ba5005e0298dc5000a014c007801317be389a009c0250026014c0028ced008e00d2009c00500a60094676803519f6009c0428cb8801f018400f803d00260d4400b801d001e3b3c20392290dc61d64a9e84ff02223bac04081f704fe48e49a180430042047402883a105de45248a240438242010200ec013007a007400b801f00c2010c002803b001e044491486e70dc61b347758fd1241e0204719800914ad00f6002801d00c2005c13f804f003e004c01d800f0222009400080bd06a2015c5b384e9004e00f4678922b0daa1b6c3ab867b19f60dd41bb840709fe075c67e90030d3e08fc00186c30cee18240678064807b00145b38040803b001400f801300760184007802506a24bd48c98085008e1d7c01386dd16963f440208cb2802f004c007801725ea003200bc005003e004c01d8061001e005c00e81ef1bde034470a86d51bea1b8403592451ae50076002801f002e0d440098061001e04440128cd319e2015c742922b19f61b54342871d047e1fe200bc00506a20184012800f0242005c0208056802f00140908351003e004c030800f0222000405e804100a20e840118143024e054c16f84db03de37d46fc8ecd1ae6053c04a80c3018a012c31b899480270014007801f004a014c0098ce9003a389470a8e1d002e37a4002805300a20dac7144017800a014c009800f004a33a400f801d1c4a385470e807100c20d44027827f002e389c78c86e700a2075c714401784fe1a14195814f002d0076002801300a6003c0128ce900c201ac08d801f006e2fc41a880410181004e0028061004a007c029800f06a2138c009804716b2009c65881c308ba0104673805d003a333c6dc86d51e56539411f8028803b0014012800f0026011c2748351003e014c5ac80610082339c0138cb108ba070c2718111000219ec676801d0d0253943c2878f1c0a1c2c677819f20061a7c0b9816320710076029867b19da09fc0278b590082) (ReplayFast.packedGroup 3 0x942748003029a0044004800d1e321b7c000808b268e001c039944d00950046004800d0002006c007805f005e0014015845d06ca0f4c03f856b2a4d003e00480010076464c042875f25e232ca001c41f001e000c20f803b0002138c9c94003801e002400680010006009c017802b011e0d9458583d30ad62832007c009002a001c00d822d009500260048051004a006c78c86e30eb2003c000919300c10026000808b004a0484009400381160006012800d0006000400480450066014400880788013005c00680250002011c78c86e31dd61b9c366806f00da000c2b88ecf241e3de4860860b0816002402c805b03fa)) (q (ReplayFast.packedGroup 2 0x16001802500120004088808b09c600fc00c800b09d2540c34f800f005e017c002805d08ba01fc04987050cbe3bac11f86bd1b720d6c1ae855115de00f409580908007000c0128007002200fc01a4011801200340008037005e28540154007801200040459347009600040458f190dbe1d84856806a8007) (q (ReplayFast.packedGroup 1 0x1b7c37186e5268e1d847758e8d009642b47ea805d00d607ec03e800b09d2540c34f804100e604ac322885f0072197c11f86bd06b60d742a88aef0121) (ReplayFast.packedGroup 0 0x1f000a003400180250012000400d80871e32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33577 : (runProg 6 (evenMask 217) (s33577,get4 s33577 0) p33577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u128 (R u116 (R u104 Z2902 104) 116) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5131,Z1018,Z1018⟩,⟨(R u121 Z2102 121),Z6579,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7688,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4328 u22 22),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u74 Z1352 74),(R Z5443 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2341,Z6846,Z2341,Z2341⟩,(R u128 Z3197 128)⟩,⟨⟨(R u91 Z554 91),Z4592,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1524 u22 22),Z5954,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2547,Z7029,Z2547,Z2547⟩,Z3469⟩,⟨⟨(R Z772 u80 80),(R Z4963 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1761 u102 102),Z6125,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u101 Z2738 101),Z7348,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z5180,Z1140,Z1140⟩,⟨(R u44 Z2171 44),Z6725,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2981 121),Z7738,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4384 u36 36),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1390 91),(R (R (R Z5469 u22 22) u36 36) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2377 u102 102),Z6892,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z639 u5 5),Z4652,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1546,Z5989,Z1546,Z1546⟩,⟨(R u116 Z2579 116),(R Z7077 u80 80),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3522⟩,⟨⟨(R Z801 u8 8),Z5039,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6286,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7390,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4214 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1164 21),Z5247,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2233 44),Z6768,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3112 57),Z7846,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4456 u120 120),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1424 91),Z5535,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,(R Z6936 u80 80),Z2412,Z2412⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R u91 Z1586 91),Z6029,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2627 116),Z7128,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3591⟩,⟨⟨(R Z908 u22 22),(R Z5084 u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1897 101),(R Z6328 u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2845,(R Z7447 u80 80),Z2845,Z2845⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4276 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5364,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2290 37),Z6796,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3167⟩,⟨⟨(R u74 Z500 74),Z4532,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1495 u85 85),(R Z5761 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2442 44),Z6987,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3373⟩,⟨⟨(R Z721 u80 80),(R Z4922 u22 22),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1659,Z6077,Z1659,Z1659⟩,⟨(R (R u116 Z2695 116) u120 120),(R Z7296 u80 80),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3642⟩,⟨⟨Z935,Z5106,Z935,Z935⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6509,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2932 121),Z7516,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1030 116),(R Z5138 u36 36),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u44 Z2118 44),Z6664,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 Z2953 57),Z7695,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4342 u22 22),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1377 27),(R (R Z5450 u22 22) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2353 u38 38),Z6854,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3201⟩,⟨⟨Z560,Z4600,Z560,Z560⟩,⟨Z1528,Z5960,Z1528,Z1528⟩,⟨Z2559,Z7057,Z2559,Z2559⟩,Z3473⟩,⟨⟨Z778,Z4995,Z778,Z778⟩,⟨(R Z1787 u36 36),Z6147,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,Z7356,Z2755,Z2755⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4152 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5188 u120 120),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2211,Z6732,Z2211,Z2211⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7757,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4407 u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1395 27),(R Z5482 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z6899,Z2382,Z2382⟩,(R u128 Z3291 128)⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨Z1551,Z5996,Z1551,Z1551⟩,⟨(R u116 Z2583 116),Z7085,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3546⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5060,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u104 Z1857 104),(R Z6305 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2807,(R Z7402 u80 80),Z2807,Z2807⟩,Z3787⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4230,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5269 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z6774,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4476 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1428 91),Z5552,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R Z6943 u80 80),Z2421,Z2421⟩,Z3319⟩,⟨⟨Z687,(R Z4720 u120 120),Z687,Z687⟩,⟨(R u91 Z1596 91),Z6038,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7135,Z2646,Z2646⟩,Z3602⟩,⟨⟨Z914,(R Z5089 u22 22),Z914,Z914⟩,⟨(R u101 Z1902 101),(R Z6344 u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2853 u120 120),(R Z7455 u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4290,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5383,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,Z6803,Z2299,Z2299⟩,(R Z3179 u64 64)⟩,⟨⟨(R u74 Z506 74),Z4552,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1500,(R (R Z5770 u36 36) u120 120),Z1500,Z1500⟩,⟨(R u128 (R u104 Z2469 104) 128),Z6995,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,Z3380⟩,⟨⟨Z731,Z4947,Z731,Z731⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6084,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2700,(R Z7302 u80 80),Z2700,Z2700⟩,Z3651⟩,⟨⟨(R u91 Z971 91),Z5110,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1997 101),Z6533,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2936 121),Z7525,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4104,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1057 21),(R Z5149 u36 36),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2131 44),Z6682,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2973 121),Z7703,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z191,(R Z4352 u22 22),Z191,Z191⟩,⟨(R u91 Z1381 91),(R Z5456 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2358,Z6875,Z2358,Z2358⟩,Z3209⟩,⟨⟨(R u44 Z583 44),Z4624,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1535,(R Z5969 u80 80),Z1535,Z1535⟩,⟨(R Z2565 u52 52),Z7063,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3491⟩,⟨⟨Z784,(R Z5013 u36 36),Z784,Z784⟩,⟨Z1811,Z6162,Z1811,Z1811⟩,⟨(R (R Z2778 u22 22) u38 38),Z7364,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,(R Z5208 u22 22),Z1148,Z1148⟩,⟨(R Z2220 u108 108),Z6738,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7782,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4424,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1399 27),(R (R Z5490 u22 22) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,Z6922,Z2398,Z2398⟩,(R u128 Z3297 128)⟩,⟨⟨Z668,(R Z4680 u120 120),Z668,Z668⟩,⟨(R u27 Z1558 27),Z6008,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2587,Z7092,Z2587,Z2587⟩,Z3563⟩,⟨⟨(R u65 Z866 65),Z5066,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),(R Z6310 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2815,(R Z7409 u80 80),Z2815,Z2815⟩,Z3813⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4240 u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u24 Z1206 24),(R Z5313 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6782 u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z486 74),(R Z4500 u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1449 21),(R Z5604 u120 120),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2430,Z6950,Z2430,Z2430⟩,Z3341⟩,⟨⟨(R u74 Z704 74),Z4905,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R u116 Z2681 116),Z7143,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3614⟩,⟨⟨Z926,(R Z5093 u22 22),Z926,Z926⟩,⟨(R u37 Z1969 37),Z6366,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2857 u120 120),(R Z7474 u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4304,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5422 u22 22),Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6833,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u74 Z510 74),(R Z4560 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1506,Z5796,Z1506,Z1506⟩,⟨(R u121 Z2516 121),Z7003,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩,⟨⟨Z761,(R Z4953 u22 22),Z761,Z761⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7311,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3666⟩,⟨⟨(R u91 Z980 91),Z5114,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u104 (R u72 Z2044 72) 104),Z6548,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R u121 Z2940 121),Z7534,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5159,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u74 Z2162 74),Z6717,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2977 121),Z7724,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z247,(R Z4360 u22 22),Z247,Z247⟩,⟨(R u91 Z1385 91),(R Z5462 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R Z6886 u80 80),Z2368,Z2368⟩,(R Z3234 u64 64)⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨Z1540,Z5973,Z1540,Z1540⟩,⟨Z2573,(R Z7071 u80 80),Z2573,Z2573⟩,Z3512⟩,⟨⟨Z793,Z5022,Z793,Z793⟩,⟨Z1817,Z6237,Z1817,Z1817⟩,⟨Z2788,Z7383,Z2788,Z2788⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4178,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z5218 u22 22) u120 120),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2226 44),Z6745,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u128 (R u116 Z3089 116) 128),Z7789,(R u128 (R u116 Z3089 116) 128),(R u128 (R u116 Z3089 116) 128)⟩⟩,⟨⟨(R u72 Z335 72),Z4444,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1404 27),Z5514,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z6929,Z2404,Z2404⟩,(R u128 Z3306 128)⟩,⟨⟨Z673,Z4690,Z673,Z673⟩,⟨(R u27 Z1572 27),Z6018,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u52 52),Z7122,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3572⟩,⟨⟨Z898,(R Z5073 u22 22),Z898,Z898⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6316 u80 80),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2829,(R Z7439 u80 80),Z2829,Z2829⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4256 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5324 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u37 Z2281 37),(R Z6788 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z496 74),Z4520,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1470,(R Z5721 u120 120),Z1470,Z1470⟩,⟨Z2434,Z6957,Z2434,Z2434⟩,Z3355⟩,⟨⟨(R u74 Z714 74),Z4910,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1629 u64 64),Z6064,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2688 116),Z7164,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3635⟩,⟨⟨Z931,(R Z5099 u22 22),Z931,Z931⟩,⟨(R u37 Z1973 37),Z6390,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2923 57),(R Z7481 u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4316 u22 22),Z141,Z141⟩,⟨(R u74 Z1345 74),(R Z5431 u22 22),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2320 101),Z6839,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3192⟩,⟨⟨(R u91 Z544 91),(R (R Z4576 u36 36) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,Z5820,Z1513,Z1513⟩,⟨(R u121 Z2529 121),Z7022,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨Z766,(R Z4957 u22 22),Z766,Z766⟩,⟨(R Z1737 u38 38),(R Z6112 u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7318,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3725⟩,⟨⟨(R u24 Z995 24),Z5125,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u57 Z2067 57),Z6560,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z7555,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1019 116),(R Z5134 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u121 Z2106 121),Z6580,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7691,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4332 u22 22) u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1353 74),(R (R Z5444 u22 22) u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2348,Z6850,Z2348,Z2348⟩,(R u128 Z3198 128)⟩,⟨⟨(R u91 Z555 91),Z4594,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1525 u22 22),Z5955,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2548,Z7034,Z2548,Z2548⟩,Z3470⟩,⟨⟨(R Z773 u80 80),(R Z4964 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1763 u102 102),Z6130,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u101 Z2740 101),Z7350,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z5181,Z1141,Z1141⟩,⟨(R u44 Z2175 44),Z6726,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2982 121),Z7739,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4396,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1391 91),(R Z5474 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2379 u102 102),Z6895,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z640 u5 5),Z4656,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1548,Z5990,Z1548,Z1548⟩,⟨(R u116 Z2580 116),(R Z7079 u80 80),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3524⟩,⟨⟨(R Z802 u8 8),Z5057,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u104 Z1851 104),(R Z6293 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2804 u102 102),Z7395,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3780⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4216 u36 36),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨(R u44 Z2235 44),Z6769,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4460,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1425 91),(R Z5542 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,(R Z6937 u80 80),Z2415,Z2415⟩,(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨Z681,Z4708,Z681,Z681⟩,⟨(R u91 Z1590 91),Z6030,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2630 116),Z7131,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3596⟩,⟨⟨(R Z909 u22 22),Z5086,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1898 101),(R Z6330 u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,(R Z7448 u80 80),Z2847,Z2847⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4280,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5374 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z6797,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3175⟩,⟨⟨(R u74 Z501 74),Z4536,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1496,(R Z5762 u36 36),Z1496,Z1496⟩,⟨(R u44 Z2448 44),Z6989,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3375⟩,⟨⟨Z724,Z4926,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6078,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2696 116) u120 120),(R Z7297 u80 80),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3644⟩,⟨⟨(R u27 Z945 27),Z5107,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6510,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2933 121),Z7517,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1031 116),Z5141,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u44 Z2119 44),Z6666,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2954 57),Z7699,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4344 u22 22),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1378 91),(R Z5451 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2354 u38 38),Z6869,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3202⟩,⟨⟨Z565,(R Z4608 u120 120),Z565,Z565⟩,⟨Z1529,Z5965,Z1529,Z1529⟩,⟨Z2560,Z7058,Z2560,Z2560⟩,Z3475⟩,⟨⟨Z780,(R Z5002 u36 36),Z780,Z780⟩,⟨(R Z1788 u36 36),Z6148,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,Z7357,Z2764,Z2764⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4154,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5189 u120 120),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2214,(R Z6733 u80 80),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7760,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4408 u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R (R Z5484 u22 22) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2388,(R Z6917 u80 80),Z2388,Z2388⟩,(R u128 Z3293 128)⟩,⟨⟨Z648,Z4672,Z648,Z648⟩,⟨Z1552,Z6005,Z1552,Z1552⟩,⟨Z2584,Z7086,Z2584,Z2584⟩,Z3547⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5061,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u116 Z1860 116),(R Z6306 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2808,(R Z7405 u80 80),Z2808,Z2808⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4232,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5270 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6776,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4490,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1429 91),(R Z5568 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R Z6944 u80 80),Z2424,Z2424⟩,Z3322⟩,⟨⟨Z691,Z4724,Z691,Z691⟩,⟨(R u91 Z1597 91),Z6040,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2675 116),Z7139,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3603⟩,⟨⟨Z916,(R Z5090 u22 22),Z916,Z916⟩,⟨(R u101 Z1903 101),Z6358,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2854 u120 120),(R Z7456 u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4292,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5419 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6804,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u74 Z507 74),(R Z4554 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1501,(R (R Z5783 u36 36) u120 120),Z1501,Z1501⟩,⟨(R u128 (R u104 Z2475 104) 128),Z6996,(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,Z3382⟩,⟨⟨Z733,(R Z4948 u120 120),Z733,Z733⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6090,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),(R Z7304 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩,⟨⟨(R u91 Z973 91),(R Z5111 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1998 101),Z6534,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2937 121),Z7526,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4108 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5151 u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u74 Z2150 74),Z6713,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2974 121),Z7718,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4354 u22 22) u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1382 91),(R Z5457 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z6876,Z2361,Z2361⟩,Z3211⟩,⟨⟨(R u74 Z593 74),Z4628,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1537,(R Z5970 u80 80),Z1537,Z1537⟩,⟨(R u116 Z2568 116),Z7065,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3495⟩,⟨⟨Z787,(R (R Z5017 u36 36) u120 120),Z787,Z787⟩,⟨Z1812,Z6164,Z1812,Z1812⟩,⟨(R (R Z2779 u22 22) u38 38),Z7365,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4168,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z5211 u22 22),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R Z2221 u108 108),Z6739,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7784,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z331 72),Z4428,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1400 27),(R Z5491 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2400,Z6923,Z2400,Z2400⟩,(R u128 Z3300 128)⟩,⟨⟨Z669,Z4684,Z669,Z669⟩,⟨(R u27 Z1560 27),Z6009,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,Z7093,Z2592,Z2592⟩,Z3564⟩,⟨⟨(R u65 Z872 65),(R Z5069 u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1882 37),(R Z6311 u80 80),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2824,(R Z7434 u80 80),Z2824,Z2824⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1208 24),(R Z5314 u22 22),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6783 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z488 74),Z4504,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1455 21),(R Z5609 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2431,Z6953,Z2431,Z2431⟩,Z3351⟩,⟨⟨Z705,(R Z4906 u22 22),Z705,Z705⟩,⟨(R u24 Z1614 24),Z6048,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u116 Z2682 116),Z7158,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3620⟩,⟨⟨Z927,(R Z5094 u22 22),Z927,Z927⟩,⟨(R u37 Z1970 37),Z6377,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u24 Z2863 24),(R Z7476 u80 80),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4308,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1329,(R Z5424 u22 22),Z1329,Z1329⟩,⟨(R u101 Z2313 101),Z6834,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u74 Z511 74),(R Z4568 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1507,(R Z5798 u120 120),Z1507,Z1507⟩,⟨(R u121 Z2519 121),Z7004,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3388⟩,⟨⟨Z763,(R Z4954 u22 22),Z763,Z763⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6109 u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),Z7314,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3668⟩,⟨⟨(R u91 Z982 91),Z5115,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6550,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u121 Z2941 121),Z7536,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5163,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u74 Z2163 74),Z6720,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2978 121),Z7725,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4364 u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z5463 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z6887,Z2371,Z2371⟩,(R u128 Z3239 128)⟩,⟨⟨Z628,Z4644,Z628,Z628⟩,⟨Z1541,Z5975,Z1541,Z1541⟩,⟨Z2574,(R Z7072 u80 80),Z2574,Z2574⟩,Z3517⟩,⟨⟨Z796,Z5026,Z796,Z796⟩,⟨(R u104 Z1845 104),Z6254,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2797,Z7385,Z2797,Z2797⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4190,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1155 24),(R Z5221 u22 22),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 Z2227 44),Z6746,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u128 (R u116 Z3096 116) 128),Z7834,(R u128 (R u116 Z3096 116) 128),(R u128 (R u116 Z3096 116) 128)⟩⟩,⟨⟨Z352,Z4446,Z352,Z352⟩,⟨(R u91 Z1421 91),Z5525,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z6930,Z2406,Z2406⟩,(R u128 Z3309 128)⟩,⟨⟨Z674,Z4692,Z674,Z674⟩,⟨(R u91 Z1580 91),Z6020,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2621 116),Z7123,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3574⟩,⟨⟨(R Z904 u22 22),Z5074,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1894 101),(R Z6325 u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2830,(R Z7441 u80 80),Z2830,Z2830⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4264,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5330 u36 36),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u37 Z2284 37),(R Z6790 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z497 74),Z4524,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1476,(R Z5734 u120 120),Z1476,Z1476⟩,⟨Z2435,Z6982,Z2435,Z2435⟩,Z3357⟩,⟨⟨(R u74 Z715 74),(R Z4911 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u128 Z1636 128),Z6065,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2689 116),Z7165,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3637⟩,⟨⟨Z932,(R Z5100 u22 22),Z932,Z932⟩,⟨(R u37 Z1974 37),Z6393,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),(R Z7486 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4320 u22 22),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u74 Z1347 74),(R Z5432 u22 22),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2322 101),Z6842,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3193⟩,⟨⟨(R u91 Z546 91),(R Z4580 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1516,Z5821,Z1516,Z1516⟩,⟨(R u121 Z2532 121),Z7024,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3446⟩,⟨⟨Z768,(R Z4958 u22 22),Z768,Z768⟩,⟨Z1752,Z6113,Z1752,Z1752⟩,⟨(R u101 Z2729 101),Z7343,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3726⟩,⟨⟨(R u24 Z1001 24),Z5127,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2086,Z6562,Z2086,Z2086⟩,⟨Z2946,Z7558,Z2946,Z2946⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4084 u36 36),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1025 116),Z5135,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2112,Z6596,Z2112,Z2112⟩,⟨(R u57 Z2951 57),Z7692,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4334 u22 22),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1355,(R Z5445 u22 22),Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6851,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u91 Z557 91),Z4596,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1526 u22 22),Z5956,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2551,(R Z7053 u80 80),Z2551,Z2551⟩,Z3471⟩,⟨⟨(R Z774 u80 80),(R Z4969 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z6145,Z1765,Z1765⟩,⟨(R Z2748 u85 85),Z7351,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5182,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2207,Z6728,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7754,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4398,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1392 91),(R Z5478 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2380 u102 102),Z6896,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3257⟩,⟨⟨(R Z642 u5 5),(R Z4660 u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1549,Z5991,Z1549,Z1549⟩,⟨(R u116 Z2581 116),(R Z7080 u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3525⟩,⟨⟨(R Z803 u8 8),(R Z5058 u22 22),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u116 Z1854 116),(R Z6294 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7400 u80 80),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1194,(R Z5258 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2236 44),Z6770,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4464,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1426 91),(R Z5544 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,(R Z6940 u80 80),Z2417,Z2417⟩,(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z685,(R Z4712 u120 120),Z685,Z685⟩,⟨(R u91 Z1591 91),Z6031,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,Z7132,Z2632,Z2632⟩,Z3598⟩,⟨⟨Z910,Z5087,Z910,Z910⟩,⟨(R u101 Z1899 101),(R Z6332 u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R Z7450 u80 80),Z2850,Z2850⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4284,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5375 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2294 37),Z6800,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3176⟩,⟨⟨(R u74 Z503 74),(R Z4540 u120 120),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1498 u85 85),(R (R Z5764 u36 36) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u104 Z2463 104),Z6990,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3376⟩,⟨⟨Z726,Z4930,Z726,Z726⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6079,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7298 u80 80),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3645⟩,⟨⟨(R u27 Z954 27),Z5108,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1995 101),Z6522,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2934 121),Z7519,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1035 116),(R Z5144 u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u44 Z2128 44),Z6668,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2955 57),Z7700,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4346 u22 22),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1379 91),(R Z5452 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6871,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3203⟩,⟨⟨Z570,Z4612,Z570,Z570⟩,⟨Z1531,Z5966,Z1531,Z1531⟩,⟨(R Z2562 u52 52),Z7059,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3488⟩,⟨⟨Z781,Z5005,Z781,Z781⟩,⟨(R Z1789 u36 36),Z6158,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7359,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u85 85),Z5190,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2217 u108 108),Z6734,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7761,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4412,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R Z5486 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2389,Z6918,Z2389,Z2389⟩,(R u128 Z3294 128)⟩,⟨⟨Z665,Z4676,Z665,Z665⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨Z2585,Z7089,Z2585,Z2585⟩,Z3550⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5062,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6307 u80 80),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2811,(R Z7406 u80 80),Z2811,Z2811⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5285,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6777,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4492,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1430 91),Z5570,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z6948,Z2427,Z2427⟩,Z3326⟩,⟨⟨(R u74 Z702 74),Z4732,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1598 91),(R Z6042 u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2676 116),Z7140,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3604⟩,⟨⟨Z918,(R Z5091 u22 22),Z918,Z918⟩,⟨(R (R u101 Z1904 101) u102 102),Z6362,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2855 u120 120),(R Z7458 u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4296,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5420 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6829,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u74 Z508 74),(R Z4556 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1503,Z5789,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z6998,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3384⟩,⟨⟨Z734,Z4951,Z734,Z734⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6092,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2706 37),(R Z7305 u80 80),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3663⟩,⟨⟨(R u91 Z977 91),Z5112,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1999 101),Z6536,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2938 121),Z7528,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5155 u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u74 Z2152 74),Z6715,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2975 121),Z7720,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4356 u22 22) u120 120),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z5460 u22 22) u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,Z6881,Z2365,Z2365⟩,(R Z3232 u64 64)⟩,⟨⟨(R u74 Z605 74),Z4632,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1538,(R Z5971 u80 80),Z1538,Z1538⟩,⟨(R u116 Z2570 116),Z7066,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3496⟩,⟨⟨Z789,(R Z5020 u36 36),Z789,Z789⟩,⟨Z1813,(R Z6234 u80 80),Z1813,Z1813⟩,⟨Z2784,Z7367,Z2784,Z2784⟩,Z3753⟩⟩,⟨⟨⟨Z35,Z4172,Z35,Z35⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5214 u22 22),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2222,Z6742,Z2222,Z2222⟩,⟨Z3052,Z7785,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z332 72),(R Z4432 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1401 27),(R Z5493 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,(R u128 Z3302 128)⟩,⟨⟨Z670,Z4686,Z670,Z670⟩,⟨(R u27 Z1564 27),Z6011,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2594,Z7118,Z2594,Z2594⟩,Z3568⟩,⟨⟨(R Z878 u85 85),Z5070,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1883 37),(R Z6312 u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2827,(R Z7435 u80 80),Z2827,Z2827⟩,Z3816⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨(R u24 Z1210 24),(R (R Z5317 u22 22) u36 36),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2276,(R Z6784 u80 80),Z2276,Z2276⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z489 74),Z4508,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u21 Z1461 21),(R Z5634 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2432,Z6954,Z2432,Z2432⟩,Z3352⟩,⟨⟨Z706,Z4908,Z706,Z706⟩,⟨(R u24 Z1620 24),Z6058,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2683 116),Z7160,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3632⟩,⟨⟨Z929,(R Z5095 u22 22),Z929,Z929⟩,⟨(R u37 Z1971 37),Z6378,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R (R Z2880 u40 40) u52 52) u64 64),(R Z7477 u80 80),(R (R (R Z2880 u40 40) u52 52) u64 64),(R (R (R Z2880 u40 40) u52 52) u64 64)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4312,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u10 10),(R (R Z5427 u22 22) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),Z6836,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u128 Z3187 128)⟩,⟨⟨(R u27 Z531 27),(R Z4572 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1510,Z5799,Z1510,Z1510⟩,⟨(R u121 Z2523 121),Z7006,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3390⟩,⟨⟨Z764,(R Z4955 u22 22),Z764,Z764⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6110 u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7315,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3670⟩,⟨⟨Z985,Z5116,Z985,Z985⟩,⟨(R u104 (R u72 Z2055 72) 104),Z6552,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R u121 Z2942 121),Z7552,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,Z5165,Z1138,Z1138⟩,⟨(R Z2164 u108 108),Z6721,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2979 121),Z7735,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4368 u22 22),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z5464 u22 22) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z6890,Z2374,Z2374⟩,(R u128 Z3240 128)⟩,⟨⟨Z630,Z4648,Z630,Z630⟩,⟨Z1543,Z5985,Z1543,Z1543⟩,⟨Z2577,(R Z7073 u80 80),Z2577,Z2577⟩,Z3519⟩,⟨⟨(R Z798 u8 8),Z5029,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u116 Z1847 116),Z6281,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7386,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1157 24),(R Z5225 u36 36),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u44 Z2229 44),(R Z6764 u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3105,Z7835,Z3105,Z3105⟩⟩,⟨⟨(R u72 Z380 72),Z4448,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1422 91),(R Z5532 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,(R Z6932 u80 80),Z2407,Z2407⟩,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z675,(R Z4696 u120 120),Z675,Z675⟩,⟨(R u91 Z1584 91),Z6021,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2623 116),Z7125,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3577⟩,⟨⟨(R Z905 u22 22),Z5077,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1895 101),(R Z6326 u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2831,(R Z7442 u80 80),Z2831,Z2831⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4268,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),Z5333,(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u37 Z2285 37),(R Z6791 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3155⟩,⟨⟨(R u74 Z498 74),Z4528,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1483,(R Z5753 u36 36),Z1483,Z1483⟩,⟨(R u44 Z2436 44),Z6983,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3359⟩,⟨⟨(R u74 Z716 74),Z4914,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u128 Z1645 128),Z6066,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2693 116),Z7170,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3639⟩,⟨⟨Z933,Z5104,Z933,Z933⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6494,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2930 121),Z7512,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4323 u22 22),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u74 Z1349 74),(R (R Z5439 u22 22) u120 120),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2325,Z6843,Z2325,Z2325⟩,Z3194⟩,⟨⟨(R u91 Z548 91),(R Z4584 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1519,(R Z5847 u120 120),Z1519,Z1519⟩,⟨Z2537,Z7025,Z2537,Z2537⟩,Z3447⟩,⟨⟨Z770,(R Z4959 u22 22),Z770,Z770⟩,⟨(R Z1759 u102 102),Z6114,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u101 Z2732 101),Z7344,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3727⟩,⟨⟨(R u24 Z1006 24),Z5129,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u121 Z2093 121),Z6564,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7559,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,Z5136,Z1029,Z1029⟩,⟨Z2117,Z6662,Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z7694,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4336 u22 22),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1368 27),(R Z5447 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2351 u38 38),Z6853,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u91 Z558 91),Z4598,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1527,Z5958,Z1527,Z1527⟩,⟨Z2558,Z7054,Z2558,Z2558⟩,Z3472⟩,⟨⟨(R Z775 u80 80),Z4991,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1786 u36 36),Z6146,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z7353,Z2753,Z2753⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4150 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5187 u120 120),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2209,Z6729,Z2209,Z2209⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7756,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R u91 Z1393 91),(R Z5481 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2381 u102 102),Z6898,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3263⟩,⟨⟨(R Z643 u5 5),Z4664,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1550,Z5992,Z1550,Z1550⟩,⟨(R u116 Z2582 116),Z7084,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3545⟩,⟨⟨Z830,Z5059,Z830,Z830⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6295 u80 80),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z2806,(R Z7401 u80 80),Z2806,Z2806⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5261,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2239 44),Z6773,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z406,Z4472,Z406,Z406⟩,⟨(R u91 Z1427 91),(R (R Z5547 u36 36) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z6941 u80 80),Z2420,Z2420⟩,Z3317⟩,⟨⟨Z686,(R Z4716 u120 120),Z686,Z686⟩,⟨(R u91 Z1592 91),Z6032,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,Z7134,Z2639,Z2639⟩,Z3599⟩,⟨⟨Z911,(R Z5088 u22 22),Z911,Z911⟩,⟨(R u101 Z1901 101),(R Z6342 u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,(R Z7451 u80 80),Z2852,Z2852⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4288,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5378 u36 36) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2296 37),Z6801,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3178⟩,⟨⟨(R u74 Z504 74),Z4548,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1499 u85 85),(R Z5766 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u128 Z2464 128),Z6992,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3378⟩,⟨⟨Z728,(R Z4937 u22 22),Z728,Z728⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6080,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7301 u80 80),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3647⟩,⟨⟨(R u91 Z967 91),Z5109,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1996 101),Z6524,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2935 121),Z7522,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u88 88),Z5146,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2129 44),Z6678,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2956 57),Z7702,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z187,(R Z4348 u22 22),Z187,Z187⟩,⟨(R u91 Z1380 91),(R (R Z5454 u22 22) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2356,Z6872,Z2356,Z2356⟩,Z3204⟩,⟨⟨(R u44 Z574 44),Z4616,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1533,Z5968,Z1533,Z1533⟩,⟨(R Z2563 u52 52),Z7062,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3489⟩,⟨⟨Z783,(R Z5012 u36 36),Z783,Z783⟩,⟨Z1799,Z6160,Z1799,Z1799⟩,⟨(R (R Z2777 u22 22) u38 38),Z7360,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4164,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z5192,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2219 u108 108),Z6737,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7766,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4420,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),(R Z5487 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,Z6921,Z2392,Z2392⟩,(R u128 Z3296 128)⟩,⟨⟨Z666,(R Z4678 u120 120),Z666,Z666⟩,⟨(R u27 Z1554 27),Z6007,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2586,Z7090,Z2586,Z2586⟩,Z3551⟩,⟨⟨(R u65 Z859 65),(R Z5063 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),(R Z6309 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2813,(R Z7408 u80 80),Z2813,Z2813⟩,Z3811⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4238 u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1199 u88 88),(R Z5294 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2246 44),(R Z6779 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2429,Z6949,Z2429,Z2429⟩,Z3339⟩,⟨⟨(R u74 Z703 74),Z4904,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1603,(R Z6044 u80 80),Z1603,Z1603⟩,⟨(R u116 Z2677 116),Z7142,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3613⟩,⟨⟨Z920,(R (R Z5092 u22 22) u36 36),Z920,Z920⟩,⟨Z1958,Z6364,Z1958,Z1958⟩,⟨(R Z2856 u120 120),(R Z7459 u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4300 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5421 u22 22) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6830,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u74 Z509 74),(R Z4558 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1504,Z5793,Z1504,Z1504⟩,⟨(R u57 Z2499 57),Z6999,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3385⟩,⟨⟨Z739,(R Z4952 u22 22),Z739,Z739⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6094,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2708 37),Z7310,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3665⟩,⟨⟨(R u91 Z979 91),Z5113,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z2000 101),Z6546,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),Z7533,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5158,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u74 Z2161 74),(R Z6716 u80 80),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2976 121),Z7721,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4358 u22 22),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1384 91),(R Z5461 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z6885,Z2367,Z2367⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4636 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1539,(R Z5972 u80 80),Z1539,Z1539⟩,⟨(R u116 Z2571 116),(R Z7068 u80 80),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3509⟩,⟨⟨Z790,Z5021,Z790,Z790⟩,⟨Z1814,(R Z6236 u80 80),Z1814,Z1814⟩,⟨Z2786,Z7368,Z2786,Z2786⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4176 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5215 u22 22),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2224 44),Z6743,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R (R Z3074 u52 52) u64 64),Z7788,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u72 Z334 72),Z4440,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1403 27),(R (R Z5504 u22 22) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z6927,Z2403,Z2403⟩,(R u128 Z3303 128)⟩,⟨⟨Z671,Z4688,Z671,Z671⟩,⟨(R u27 Z1571 27),Z6012,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u52 52),Z7119,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3570⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R u37 Z1885 37),(R Z6314 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2828,(R Z7438 u80 80),Z2828,Z2828⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4254 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1219 24),(R Z5320 u22 22),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u37 Z2278 37),(R Z6787 u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z492 74),(R Z4516 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u21 Z1467 21),(R (R Z5713 u36 36) u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2433,Z6956,Z2433,Z2433⟩,Z3353⟩,⟨⟨Z707,Z4909,Z707,Z707⟩,⟨(R u24 Z1623 24),Z6062,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 Z2687 116),Z7161,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3633⟩,⟨⟨Z930,(R (R Z5098 u22 22) u120 120),Z930,Z930⟩,⟨(R u37 Z1972 37),Z6381,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2915 57),(R Z7480 u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3854⟩⟩,⟨⟨⟨Z139,(R Z4314 u22 22),Z139,Z139⟩,⟨(R Z1331 u10 10),(R Z5429 u22 22),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),Z6837,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 Z3188 128)⟩,⟨⟨(R u91 Z541 91),(R (R Z4575 u36 36) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,(R Z5819 u120 120),Z1512,Z1512⟩,⟨(R u121 Z2525 121),Z7007,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3441⟩,⟨⟨Z765,(R (R Z4956 u22 22) u36 36),Z765,Z765⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6111 u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7317,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3697⟩,⟨⟨Z989,(R Z5123 u120 120),Z989,Z989⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6558,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2944 121),Z7554,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R Z5174 u120 120),Z1139,Z1139⟩,⟨Z2170,Z6722,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7736,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4380,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1389 91),(R (R Z5466 u22 22) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2376 u102 102),Z6891,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u128 Z3245 128)⟩,⟨⟨Z634,Z4650,Z634,Z634⟩,⟨Z1544,Z5987,Z1544,Z1544⟩,⟨(R u116 Z2578 116),(R Z7076 u80 80),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3521⟩,⟨⟨(R Z799 u8 8),Z5033,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1848,Z6283,Z1848,Z1848⟩,⟨(R (R Z2802 u102 102) u120 120),Z7389,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4198,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1158 24),Z5228,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2230 44),Z6765,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),Z7840,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4452,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u91 Z1423 91),Z5533,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,(R Z6935 u80 80),Z2409,Z2409⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z679,Z4700,Z679,Z679⟩,⟨(R u91 Z1585 91),Z6023,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2626 116),Z7126,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3579⟩,⟨⟨(R Z906 u22 22),Z5082,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1896 101),(R Z6327 u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2832,(R Z7444 u80 80),Z2832,Z2832⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4272,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5363 u36 36),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u37 Z2287 37),Z6795,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3158⟩,⟨⟨(R u74 Z499 74),Z4530,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1494 u85 85),(R (R Z5757 u36 36) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2439,Z6986,Z2439,Z2439⟩,Z3372⟩,⟨⟨Z717,Z4918,Z717,Z717⟩,⟨(R (R Z1653 u80 80) u88 88),Z6068,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7293 u80 80),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3641⟩,⟨⟨Z934,(R Z5105 u36 36),Z934,Z934⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6496,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2931 121),Z7513,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4324 u22 22),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u74 Z1350 74),(R Z5441 u22 22),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2329,Z6845,Z2329,Z2329⟩,(R u128 Z3195 128)⟩,⟨⟨(R u91 Z550 91),(R Z4588 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1521 u22 22),Z5953,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2541,Z7028,Z2541,Z2541⟩,Z3449⟩,⟨⟨(R Z771 u80 80),(R (R Z4962 u22 22) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1760 u102 102),Z6116,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u101 Z2734 101),Z7347,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3729⟩,⟨⟨(R Z1013 u52 52),Z5130,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u121 Z2096 121),Z6577,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),Z7564,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4064 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33577 ok33577)
