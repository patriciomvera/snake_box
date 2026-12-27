import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s20508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (node (lf 128104984289417) (lf 1071977669606621276) (lf 128104984289417) (lf 128104984289417)) (node (lf 12839492372788973043740) (lf 9445723845626832846880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14167680481138641207360)) (node (node (lf 10470137988) (lf 1035937876733116456) (lf 10470137988) (lf 10470137988)) (node (lf 483379) (lf 8781532959386884407304) (lf 483379) (lf 483379)) (node (lf 134705812644037) (lf 8707863109667572662340) (lf 134705812644037) (lf 134705812644037)) (lf 3547567)) (node (node (lf 102815008792731) (lf 9298167921729048674362) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 1062957273595084868) (lf 8523341883) (lf 8523341883)) (lf 1135037413930598572) (lf 15302418532)) (node (node (lf 88521357631641) (lf 107764153155652) (lf 88521357631641) (lf 88521357631641)) (node (lf 7449731087) (lf 8707908115977032499214) (lf 7449731087) (lf 7449731087)) (lf 2089207) (lf 92369580261406))) (node (node (node (lf 1597587) (lf 7896161310237346398232) (lf 1597587) (lf 1597587)) (node (lf 128655344124076) (lf 882782501905924104) (lf 128655344124076) (lf 128655344124076)) (node (lf 69825498701911) (lf 8707745998485074772004) (lf 69825498701911) (lf 69825498701911)) (lf 3383707)) (node (node (lf 1204243) (lf 9298275998224501112872) (lf 1204243) (lf 1204243)) (node (lf 2023609) (lf 9445795890026731372552) (lf 2023609) (lf 2023609)) (node (lf 9076870068535266394278) (lf 8781713150650979549278) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195229)) (node (node (lf 88521223397517) (lf 1117010368754810966) (lf 88521223397517) (lf 88521223397517)) (node (lf 70922862567457) (lf 1062977064804384872) (lf 70922862567457) (lf 70922862567457)) (lf 2105583) (lf 109964250480692)) (node (node (lf 1859747) (lf 882803942785318926) (lf 1859747) (lf 1859747)) (node (lf 8043744303020015894674) (lf 1044919782925107226) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114833147) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 1035937875927810076) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 8781289765007005958152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332690051105) (lf 130853695766576) (lf 53332690051105) (lf 53332690051105)) (lf 3293467)) (node (node (lf 14295441541) (lf 9150593961442522431532) (lf 14295441541) (lf 14295441541)) (node (lf 8120639529) (lf 87970325954592) (lf 8120639529) (lf 8120639529)) (lf 15638241481) (lf 3309933)) (node (node (lf 52228882915343) (lf 9150593983432754987092) (lf 52228882915343) (lf 52228882915343)) (node (lf 1728707) (lf 8707583856803861233678) (lf 1728707) (lf 1728707)) (lf 2007251) (lf 963886881576763476)) (node (node (lf 125905692598437) (lf 98417297031204) (lf 125905692598437) (lf 125905692598437)) (node (lf 135254830145686) (lf 90170691190816) (lf 135254830145686) (lf 135254830145686)) (lf 141304224719069) (lf 117659421818926))) (node (node (node (lf 1188972293469052934) (lf 9150368779262130241576) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416605737) (lf 8117306057544056471560) (lf 35737416605737) (lf 35737416605737)) (node (lf 1153045214564941984) (lf 15838576700) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326257)) (node (node (lf 10671546503) (lf 1026930677881012270) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 96766418976816) (lf 35738222026805) (lf 35738222026805)) (lf 16846282987) (lf 3359103)) (node (node (lf 7010483411371519295630) (lf 98415417982984) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 128106595131529) (lf 990869989521588238) (lf 128106595131529) (lf 128106595131529)) (lf 8389566517) (lf 85772107743256)) (node (node (lf 11745419399) (lf 127555362160700) (lf 11745419399) (lf 11745419399)) (node (lf 6241869851) (lf 8117450185926272122912) (lf 6241869851) (lf 6241869851)) (lf 9445881518900173848766) (lf 138551351017536)))) (node (node (node (node (lf 155655) (lf 6862945483724127797272) (lf 155655) (lf 155655)) (node (lf 8560118005452542083208) (lf 1071978769118249054) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 139103053766869) (lf 8781695102167609573408) (lf 139103053766869) (lf 139103053766869)) (lf 17249050873)) (node (node (lf 1171471) (lf 7896161319033439420456) (lf 1171471) (lf 1171471)) (node (lf 1466531) (lf 130851011411976) (lf 1466531) (lf 1466531)) (node (lf 134706081079461) (lf 130856648556636) (lf 134706081079461) (lf 134706081079461)) (lf 3260741)) (node (node (lf 120407194820755) (lf 1117002671636545600) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114341567) (lf 14899314782) (lf 17114341567) (lf 17114341567)) (lf 13503584176538450182222) (lf 17047249022)) (node (node (lf 106113677893785) (lf 120958292688988) (lf 106113677893785) (lf 106113677893785)) (node (lf 16040845519) (lf 6493992588950267789338) (lf 16040845519) (lf 16040845519)) (lf 8121131113) (lf 123155906297886))) (node (node (node (lf 2483101701) (lf 8265105198911463276568) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 1044912088491556872) (lf 33538393350181) (lf 33538393350181)) (node (lf 123710025195679) (lf 882802288551755824) (lf 123710025195679) (lf 123710025195679)) (lf 3260681)) (node (node (lf 10403111059) (lf 8412499018511429255212) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 738675010679635994) (lf 1564839) (lf 1564839)) (lf 1908841) (lf 3342685)) (node (node (lf 121506572230797) (lf 1135030264822464608) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 6493947546356924235790) (lf 106115691323553) (lf 106115691323553)) (lf 2105581) (lf 954870336271843392)) (node (node (lf 55528894308389) (lf 1071955127135223822) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832804051) (lf 8781532969282489057306) (lf 14832804051) (lf 14832804051)) (lf 17114816747) (lf 139649252048936))) (node (node (node (lf 2617368583) (lf 900814494077648926) (lf 2617368583) (lf 2617368583)) (node (lf 12819243183) (lf 84671522357256) (lf 12819243183) (lf 12819243183)) (node (lf 8657838173) (lf 8707854091473201627184) (lf 8657838173) (lf 8657838173)) (lf 3277089)) (node (node (lf 954848893111255172) (lf 9371972904725949218860) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 1044923083876270112) (lf 16711622837) (lf 16711622837)) (lf 16712016073) (lf 3309935)) (node (node (lf 105014166282395) (lf 9298185957018279116896) (lf 105014166282395) (lf 105014166282395)) (node (lf 1459212463387459588) (lf 7231862345302922264590) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2023635) (lf 1026943873429831776)) (node (node (lf 8412526040113757855906) (lf 1062947929356861476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8120967255) (lf 8781388857392947822624) (lf 8120967255) (lf 8120967255)) (lf 1153060609606910172) (lf 136351119769646))) (node (node (node (lf 110512261111943) (lf 9297969753449839362088) (lf 110512261111943) (lf 110512261111943)) (node (lf 1369129474381430828) (lf 7231916385199915925512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8634112179769926238370) (lf 1071977664975962172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717)) (node (node (lf 18143619768329) (lf 9298194936729743179822) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723570860085) (lf 999895883695505456) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 3539327)) (node (node (lf 8191210140627843072142) (lf 1044933528968298504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876623) (lf 8117450176030667472910) (lf 876623) (lf 876623)) (lf 16712114357) (lf 98966247473176)) (node (node (lf 26940786647049) (lf 1044942877702815812) (lf 26940786647049) (lf 26940786647049)) (node (lf 16846135515) (lf 8781532972581023940640) (lf 16846135515) (lf 16846135515)) (lf 70927023841377) (lf 15302459492)))) (node (node (node (node (lf 1106053) (lf 8264898033328603856920) (lf 1106053) (lf 1106053)) (node (lf 12550791341) (lf 1071986465699643500) (lf 12550791341) (lf 12550791341)) (node (lf 123709890928797) (lf 96768029491236) (lf 123709890928797) (lf 123709890928797)) (lf 141304224555201)) (node (node (lf 9961593105864873598986) (lf 8265105207707556298792) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11363716799950966136882) (lf 8781641045777941495816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9003074085041039229092) (lf 140753058660456) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195211)) (node (node (lf 981886983818403986) (lf 9298167925027583557696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 17181016192) (lf 12819226783) (lf 12819226783)) (lf 16040943791) (lf 963877532842246168)) (node (node (lf 1008911880453079196) (lf 127555362455656) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1843407) (lf 8781388854094412939290) (lf 1843407) (lf 1843407)) (lf 1153058410315284712) (lf 95668786282536))) (node (node (node (lf 1122437) (lf 9150593950447406153752) (lf 1122437) (lf 1122437)) (node (lf 11879686309) (lf 6493893499862860808200) (lf 11879686309) (lf 11879686309)) (node (lf 9371954918371161194702) (lf 8117450194722365145136) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211535)) (node (node (lf 14295441555) (lf 9297969755648862617644) (lf 14295441555) (lf 14295441555)) (node (lf 2023591) (lf 10335911962) (lf 2023591) (lf 2023591)) (lf 66527500738601) (lf 3342687)) (node (node (lf 14832345229) (lf 1117019164847833190) (lf 14832345229) (lf 14832345229)) (node (lf 869299194036617376) (lf 8707556835206096961550) (lf 869299194036617376) (lf 869299194036617376)) (lf 2105521) (lf 1144021520621748288)) (node (node (lf 88255274414891845003001860) (lf 1112479278651703328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16443482325) (lf 8707854079378573721626) (lf 16443482325) (lf 16443482325)) (lf 16846119099) (lf 125355869110316))) (node (node (node (lf 10134610055) (lf 900814494748737576) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 6051252706886319079432) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101321437) (lf 8707908134668730171440) (lf 15101321437) (lf 15101321437)) (lf 3309861)) (node (node (lf 954862087519273092) (lf 9150395804158429397038) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416524441) (lf 792723703766319140) (lf 12416524441) (lf 12416524441)) (lf 9150634525732254580904) (lf 3408249)) (node (node (lf 122606352326799) (lf 9298276031209849946212) (lf 122606352326799) (lf 122606352326799)) (node (lf 117111478853765) (lf 8707601871202370748430) (lf 117111478853765) (lf 117111478853765)) (lf 2056371) (lf 1144037463741677664)) (node (node (lf 8412526040113757855876) (lf 12013928496) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6510256153) (lf 8560081971703559094304) (lf 6510256153) (lf 6510256153)) (lf 70927023726687) (lf 138550545711156))) (node (node (node (lf 900803497552822404) (lf 900825489865179176) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702697) (lf 8781442887394336833544) (lf 11879702697) (lf 11879702697)) (node (lf 57731139018789) (lf 130855037943876) (lf 57731139018789) (lf 57731139018789)) (lf 3424567)) (node (node (lf 10268893321) (lf 8265006135112823734324) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311917) (lf 107761535320124) (lf 68723839311917) (lf 68723839311917)) (lf 13429788191944845590572) (lf 13087604776)) (node (node (lf 35736342732825) (lf 1153019920025387016) (lf 35736342732825) (lf 35736342732825)) (node (lf 1794255) (lf 8781532962685419290638) (lf 1794255) (lf 1794255)) (lf 16443547861) (lf 136349643374616)) (node (node (lf 89464347826474012186542088) (lf 15570722920) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14967070875) (lf 127554087092256) (lf 14967070875) (lf 14967070875)) (lf 70927023611969) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 963880281621315608) (lf 1204359) (lf 1204359)) (node (lf 15772016803) (lf 720652915320291336) (lf 15772016803) (lf 15772016803)) (node (lf 1135030266232520860) (lf 882795691481989156) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9482770506747171569856)) (node (node (lf 113260302033030) (lf 9298167911833444024360) (lf 113260302033030) (lf 113260302033030)) (node (lf 1515699) (lf 8781650052977196253192) (lf 1515699) (lf 1515699)) (node (lf 9003074085041038983332) (lf 8707908158857985982556) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424599)) (node (node (lf 51129505521691) (lf 9372062987713613070400) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356162593) (lf 1071977666989375580) (lf 35738356162593) (lf 35738356162593)) (lf 17114718383) (lf 109964250382376)) (node (node (lf 2617548835) (lf 140749501988992) (lf 2617548835) (lf 2617548835)) (node (lf 14698586323) (lf 8560081968405024210970) (lf 14698586323) (lf 14698586323)) (lf 1153058410315186360) (lf 13423149096))) (node (node (node (lf 11074117765) (lf 8264916049926136627228) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 8117206978352254140424) (lf 15906218149) (lf 15906218149)) (node (lf 9371954918370892693662) (lf 120958090969136) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326223)) (node (node (lf 10537345157) (lf 8412580083304722071596) (lf 10537345157) (lf 10537345157)) (node (lf 4362543157) (lf 1062934183850901530) (lf 4362543157) (lf 4362543157)) (lf 16712016103) (lf 3178861)) (node (node (lf 52229017165851) (lf 8265105231896812109908) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933327044768) (lf 7231844330904412749838) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 111830139851395718072385586) (lf 125357748936804)) (node (node (lf 125905424130211) (lf 1044933530578911264) (lf 125905424130211) (lf 125905424130211)) (node (lf 12618104422856248672278) (lf 8781713113267584204826) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492541) (lf 98967723868206))) (node (node (node (lf 9740061028098481635332) (lf 9371720700947792756776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 8117288043145546956808) (lf 131403384938639) (lf 131403384938639)) (node (lf 141302345490593) (lf 1153029265336860732) (lf 141302345490593) (lf 141302345490593)) (lf 3178801)) (node (node (lf 10268893319) (lf 9297996778346138517550) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 990882087370981412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8255299691) (lf 3219847)) (node (node (lf 122606218076303) (lf 806222407751811080) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 8560081961807954444302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9224480056518695862450) (lf 1135043458626453624)) (node (node (lf 11745435815) (lf 1112519961656279088) (lf 11745435815) (lf 11745435815)) (node (lf 1549304248285167640) (lf 990879885126238240) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 140203773386943) (lf 116561118134336))) (node (node (node (lf 900812294652502148) (lf 9150449844055423057960) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12953460909) (lf 1044909887320457224) (lf 12953460909) (lf 12953460909)) (node (lf 130307497681061) (lf 8707854102468317904964) (lf 130307497681061) (lf 130307497681061)) (lf 3195197)) (node (node (lf 12416393353) (lf 9298185932829023305780) (lf 12416393353) (lf 12416393353)) (node (lf 95509714830349899516968988) (lf 129751768203324) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980484325) (lf 1638595)) (node (node (lf 10625756950164884652056) (lf 98418102992944) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925339) (lf 129751902421006) (lf 1925339) (lf 1925339)) (lf 1040503) (lf 116558702215196)) (node (node (lf 128104984289445) (lf 15973376110) (lf 128104984289445) (lf 128104984289445)) (node (lf 1810525) (lf 8191345248612301635616) (lf 1810525) (lf 1810525)) (lf 70926620958785) (lf 126459138850916))))) (node (node (node (node (node (lf 155653) (lf 139654620758136) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 1112519964609069148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12839492374438441811996) (lf 8707863089876363362336) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17249067257)) (node (node (lf 11543879812) (lf 1117002670025932840) (lf 11543879812) (lf 11543879812)) (node (lf 417827) (lf 120955406614536) (lf 417827) (lf 417827)) (node (lf 134705812644005) (lf 8781650085962545086532) (lf 134705812644005) (lf 134705812644005)) (lf 3178821)) (node (node (lf 120407194837147) (lf 9298185936127558189114) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575611) (lf 1071964472849842244) (lf 12953575611) (lf 12953575611)) (lf 1957999) (lf 15436636262)) (node (node (lf 106113677910173) (lf 135802840514628) (lf 106113677910173) (lf 106113677910173)) (node (lf 1827023) (lf 8781695092272004923406) (lf 1827023) (lf 1827023)) (lf 2023655) (lf 94568603549726))) (node (node (node (lf 1597603) (lf 8265096191712208519192) (lf 1597603) (lf 1597603)) (node (lf 128655344107682) (lf 9396355080) (lf 128655344107682) (lf 128655344107682)) (node (lf 105785658228184424664186958) (lf 120957285662756) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178761)) (node (node (lf 1237139) (lf 9372062974519473537064) (lf 1237139) (lf 1237139)) (node (lf 1564851) (lf 9530605582) (lf 1564851) (lf 1564851)) (lf 1108013067185963174) (lf 3244381)) (node (node (lf 121506840682651) (lf 1144031966519083094) (lf 121506840682651) (lf 121506840682651)) (node (lf 35737953509409) (lf 1071984264059142248) (lf 35737953509409) (lf 35737953509409)) (lf 1958065) (lf 1008913530995081268)) (node (node (lf 1351717) (lf 12013649934) (lf 1351717) (lf 1351717)) (node (lf 1744981) (lf 8117450182627737239578) (lf 1744981) (lf 1744981)) (lf 16980599019) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 1117002669220626460) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 6493947543058389352456) (lf 1433647) (lf 1433647)) (node (lf 8657838175) (lf 140749300564016) (lf 8657838175) (lf 8657838175)) (lf 3178785)) (node (node (lf 14295670937) (lf 8486529189186280128556) (lf 14295670937) (lf 14295670937)) (node (lf 12953526453) (lf 882793497290637344) (lf 12953526453) (lf 12953526453)) (lf 15638241449) (lf 3342701)) (node (node (lf 52228882882575) (lf 8412724221582542372950) (lf 52228882882575) (lf 52228882882575)) (node (lf 1859779) (lf 8781370833098833657870) (lf 1859779) (lf 1859779)) (lf 2007219) (lf 1008922877850550356)) (node (node (lf 125905424130181) (lf 882803944261713956) (lf 125905424130181) (lf 125905424130181)) (node (lf 6510272597) (lf 8117306070738196004896) (lf 6510272597) (lf 6510272597)) (lf 9445872513900345131228) (lf 123156980039726))) (node (node (node (lf 1188972293469052932) (lf 9297942731852075089960) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11215908654132681343016) (lf 8191093033839028895752) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15504023779) (lf 15972810812) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 14429708439) (lf 1035937877135769646) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 882802293383659568) (lf 35738222026797) (lf 35738222026797)) (lf 1958123) (lf 3383707)) (node (node (lf 8191075032088930599054) (lf 135798813327368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15638012041) (lf 1044913185855340558) (lf 15638012041) (lf 15638012041)) (lf 16980582645) (lf 86871619387416)) (node (node (lf 15503581351) (lf 130853897093180) (lf 15503581351) (lf 15503581351)) (node (lf 6376087579) (lf 8191237162221244547104) (lf 6376087579) (lf 6376087579)) (lf 9408965512754617893054) (lf 139650862661696)))) (node (node (node (node (lf 286727) (lf 900812294651707416) (lf 286727) (lf 286727)) (node (lf 8560118009301034123400) (lf 1062977067421630568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121510733455517) (lf 8781713116566119088160) (lf 121510733455517) (lf 121510733455517)) (lf 141304224751809)) (node (node (lf 9961448981879698046982) (lf 8265096200508301541416) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466515) (lf 8191345235418162102280) (lf 1466515) (lf 1466515)) (node (lf 130307497435301) (lf 129757271130206) (lf 130307497435301) (lf 130307497435301)) (lf 3293509)) (node (node (lf 120409073901723) (lf 1135017070146060352) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 15570403432) (lf 12819325103) (lf 12819325103)) (lf 13503516619794991923246) (lf 878307490654584856)) (node (node (lf 123708011454617) (lf 135804451127388) (lf 123708011454617) (lf 123708011454617)) (node (lf 14966972559) (lf 738675005310926874) (lf 14966972559) (lf 14966972559)) (lf 8658034793) (lf 125354929586206))) (node (node (node (lf 4630585349) (lf 8412679151501408124952) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 1062926487001071624) (lf 59926672416805) (lf 59926672416805)) (node (lf 140202833862871) (lf 11811651632) (lf 140202833862871) (lf 140202833862871)) (lf 3293449)) (node (node (lf 14161240211) (lf 6862999537914772619308) (lf 14161240211) (lf 14161240211)) (node (lf 1564823) (lf 792718206208180250) (lf 1564823) (lf 1564823)) (lf 66527500755045) (lf 3162463)) (node (node (lf 10805813389) (lf 1144037464077221984) (lf 10805813389) (lf 10805813389)) (node (lf 141300197744801) (lf 693632411967373326) (lf 141300197744801) (lf 141300197744801)) (lf 1941681) (lf 1008913531800387648)) (node (node (lf 88253503491431971867082756) (lf 1153019920428040206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295916741) (lf 120956614574106) (lf 14295916741) (lf 14295916741)) (lf 17114816731) (lf 105564659515436))) (node (node (node (lf 9597689991) (lf 8264916051025648255006) (lf 9597689991) (lf 9597689991)) (node (lf 11879702671) (lf 8117261021547782684680) (lf 11879702671) (lf 11879702671)) (node (lf 6510321697) (lf 8781641067768174051376) (lf 6510321697) (lf 6510321697)) (lf 3326241)) (node (node (lf 954862087519273106) (lf 9150620983040286703660) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526441) (lf 1062937482385784864) (lf 12953526441) (lf 12953526441)) (lf 16712016041) (lf 3482023)) (node (node (lf 122606352326811) (lf 9298276029010826690656) (lf 122606352326811) (lf 122606352326811)) (node (lf 1459221259480481796) (lf 90169483231246) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2023603) (lf 1035951072684589152)) (node (node (lf 8412490009117514285188) (lf 1071955128611618852) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510272537) (lf 7231916398394055458848) (lf 6510272537) (lf 6510272537)) (lf 1139548161054703836) (lf 139649654702126))) (node (node (node (lf 92919001325701) (lf 7084387486198430908456) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369129474381430824) (lf 96766150443016) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1876069) (lf 120959433146436) (lf 1876069) (lf 1876069)) (lf 3522869)) (node (node (lf 2214797321) (lf 9298276001523035996206) (lf 2214797321) (lf 2214797321)) (node (lf 35738221977645) (lf 1044931879969292336) (lf 35738221977645) (lf 35738221977645)) (lf 1639378441399517284) (lf 3211649)) (node (node (lf 8191210140077751713934) (lf 1112516660436992008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876635) (lf 8191237152325639897102) (lf 876635) (lf 876635)) (lf 16980549861) (lf 105563317338136)) (node (node (lf 57727649128485) (lf 1062957276212330564) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832853147) (lf 9445615759235775758368) (lf 14832853147) (lf 14832853147)) (lf 70927023841345) (lf 16644636792)))) (node (node (node (node (lf 1204357) (lf 9297915701458217795608) (lf 1204357) (lf 1204357)) (node (lf 15772016813) (lf 1112519965682810988) (lf 15772016813) (lf 15772016813)) (node (lf 139103053717661) (lf 8117360116132747804708) (lf 139103053717661) (lf 139103053717661)) (lf 17249018081)) (node (node (lf 81605370723245044522893318) (lf 9150548923247225389096) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622757) (lf 9445723832432693313544) (lf 12416622757) (lf 12416622757)) (node (lf 8707908163813707907236) (lf 130857722298476) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244363)) (node (node (lf 981886983952621714) (lf 9371954901322555981888) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 999920072951316572) (lf 17114325167) (lf 17114325167)) (lf 17114718439) (lf 1008913529116033048)) (node (node (lf 1008911880453079192) (lf 129754385711212) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1843401) (lf 7231916395095520575514) (lf 1843401) (lf 1843401)) (lf 9445854497302812360888) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 9371954879332323426328) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 639585917903945736) (lf 11879686285) (lf 11879686285)) (node (lf 8265145767599913156766) (lf 8191237171017337569328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244303)) (node (node (lf 12147990675) (lf 9371756731943835041836) (lf 12147990675) (lf 12147990675)) (node (lf 2023575) (lf 990876589812842522) (lf 2023575) (lf 2023575)) (lf 1621353597059760168) (lf 3424615)) (node (node (lf 990879889489084556) (lf 1135043458961997944) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119024) (lf 6051252710184853962766) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153052362330144944) (lf 116561655914580)) (node (node (lf 88255274414894044227608580) (lf 98417028595744) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16443416773) (lf 8781641055673546145818) (lf 16443416773) (lf 16443416773)) (lf 2072701) (lf 136350985551916))) (node (node (node (lf 11208351879) (lf 8264916056523206393896) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 6493974564656153624584) (lf 11745419407) (lf 11745419407)) (node (lf 141302345490653) (lf 990899676335603772) (lf 141302345490653) (lf 141302345490653)) (lf 3424553)) (node (node (lf 5838659603) (lf 9297969756748374245422) (lf 5838659603) (lf 5838659603)) (node (lf 16711622825) (lf 90169349210148) (lf 16711622825) (lf 16711622825)) (lf 1925227) (lf 3449251)) (node (node (lf 122608365609119) (lf 9372063007504822370404) (lf 122608365609119) (lf 122608365609119)) (node (lf 1026937276696404162) (lf 8781388847497343172622) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1859795) (lf 1135032463510175844)) (node (node (lf 3154452519) (lf 16577331248) (lf 3154452519) (lf 3154452519)) (node (lf 8120868889) (lf 8707655924293503942688) (lf 8120868889) (lf 8120868889)) (lf 115457138711704186634616894) (lf 105565599039546))) (node (node (node (lf 900812293645844612) (lf 8265006128515753967656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953460911) (lf 882780298319200264) (lf 12953460911) (lf 12953460911)) (node (lf 59930162274341) (lf 140750642741316) (lf 59930162274341) (lf 59930162274341)) (lf 3391803)) (node (node (lf 88520954929289) (lf 9150449850652492824628) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311901) (lf 1146940) (lf 68723839311901) (lf 68723839311901)) (lf 1639378441399468076) (lf 11677491246)) (node (node (lf 53330676293661) (lf 98415821291534) (lf 53330676293661) (lf 53330676293661)) (node (lf 1925327) (lf 120955809267726) (lf 1925327) (lf 1925327)) (lf 16443547829) (lf 138548666662936)) (node (node (lf 92919941079177) (lf 16577790056) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569883) (lf 129753110380576) (lf 14698569883) (lf 14698569883)) (lf 70926889590881) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 1008916277895102488) (lf 1335431) (lf 1335431)) (node (lf 15772115119) (lf 738667313829806088) (lf 15772115119) (lf 15772115119)) (node (lf 1135028616763703452) (lf 990882084149493796) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3195139)) (node (node (lf 113261375774854) (lf 9371954888128416448552) (lf 113261375774854) (lf 113261375774854)) (node (lf 1564857) (lf 8707908112678497615880) (lf 1564857) (lf 1564857)) (node (lf 61029942616103) (lf 8781695135152958406748) (lf 61029942616103) (lf 61029942616103)) (lf 3227993)) (node (node (lf 51131384569883) (lf 9372081002112122585152) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222010417) (lf 1044957168736731230) (lf 35738222010417) (lf 35738222010417)) (lf 9372022478413690945710) (lf 1008913530189774888)) (node (node (lf 11208532131) (lf 140754065391744) (lf 11208532131) (lf 11208532131)) (node (lf 14295916691) (lf 8707655920994969059354) (lf 14295916691) (lf 14295916691)) (lf 8523849851) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 9297933718055750565916) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 8190993954647226564616) (lf 15906218125) (lf 15906218125)) (node (lf 1843297) (lf 122057602613296) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 12147990681) (lf 9298023798844391161900) (lf 12147990681) (lf 12147990681)) (node (lf 3825639465) (lf 1071941383105658906) (lf 3825639465) (lf 3825639465)) (lf 15638257865) (lf 3195245)) (node (node (lf 18144022421519) (lf 8412679184486756958292) (lf 18144022421519) (lf 18144022421519)) (node (lf 1153027619828400288) (lf 87970459942926) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2023669) (lf 126457260564582)) (node (node (lf 125906229436579) (lf 1112518861070893088) (lf 125906229436579) (lf 125906229436579)) (node (lf 135254830145746) (lf 6493992592248802672672) (lf 135254830145746) (lf 135254830145746)) (lf 70926889361469) (lf 102266258800686))) (node (node (node (lf 1188963496369373188) (lf 6641611585233067819048) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8781505959783715618958) (lf 8707583853505326350344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 17248821469) (lf 14764703804) (lf 17248821469) (lf 17248821469)) (lf 3211569)) (node (node (lf 14429659287) (lf 8486367060699206123566) (lf 14429659287) (lf 14429659287)) (node (lf 12819325083) (lf 999889286625738788) (lf 12819325083) (lf 12819325083)) (lf 16846266603) (lf 3416479)) (node (node (lf 122608365592731) (lf 1112467182413004808) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026937276495052932) (lf 8707655914397899292686) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007157) (lf 1144050653250650179)) (node (node (lf 11342766215) (lf 107764152565820) (lf 11342766215) (lf 11342766215)) (node (lf 1549304248956256280) (lf 1044923081459990560) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445881521099734106334) (lf 123158187999296))) (node (node (node (lf 122891) (lf 9298023796645367906344) (lf 122891) (lf 122891)) (node (lf 864788446912544936) (lf 107761266884616) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 125909316706469) (lf 8781641078763290329156) (lf 125909316706469) (lf 125909316706469)) (lf 3277117)) (node (node (lf 101715631349897) (lf 8265006138411358617658) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592315) (lf 13154484292) (lf 4362592315) (lf 4362592315)) (lf 15906676909) (lf 14228676692)) (node (node (lf 10625756967207516225564) (lf 135801498337328) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128657491869890) (lf 130851414065166) (lf 128657491869890) (lf 128657491869890)) (lf 974951) (lf 117658213859356)) (node (node (lf 101716168319113) (lf 17181335680) (lf 101716168319113) (lf 101716168319113)) (node (lf 12839492374438441861204) (lf 8560280130087163756576) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 14167680482238421467232) (lf 136354743648356))))) (node (node (node (node (node (lf 286725) (lf 139654889193596) (lf 286725) (lf 286725)) (node (lf 8560118009301034123428) (lf 1044957171353976926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709890978005) (lf 8781650066171335786528) (lf 123709890978005) (lf 123709890978005)) (lf 17249067201)) (node (node (lf 11544002701) (lf 1135017068535447592) (lf 11544002701) (lf 11544002701)) (node (lf 1482931) (lf 122054918258696) (lf 1482931) (lf 1482931)) (node (lf 128108474179749) (lf 122060555403356) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 120409073885339) (lf 963880284305670208) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 1153029266142658628) (lf 12953575599) (lf 12953575599)) (lf 69826438324327) (lf 16644595832)) (node (node (lf 123705863954589) (lf 1466508) (lf 123705863954589) (lf 123705863954589)) (node (lf 1958095) (lf 7231844337501482516506) (lf 1958095) (lf 1958095)) (lf 2023639) (lf 105563719991326))) (node (node (node (lf 873787397950718084) (lf 8412670144302153367576) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344124066) (lf 990868892963012616) (lf 128655344124066) (lf 128655344124066)) (node (lf 105785658228184424664121374) (lf 127554355527716) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211529)) (node (node (lf 1269907) (lf 9372080988917983051816) (lf 1269907) (lf 1269907)) (node (lf 1466535) (lf 990869992743075854) (lf 1466535) (lf 1466535)) (lf 1108016365787996326) (lf 3277149)) (node (node (lf 10537361549) (lf 1026943873765376096) (lf 10537361549) (lf 10537361549)) (node (lf 70922862469153) (lf 1153049057351958632) (lf 70922862469153) (lf 70922862469153)) (lf 1941737) (lf 1135014320561684532)) (node (node (lf 29139809902627) (lf 1044933529370951694) (lf 29139809902627) (lf 29139809902627)) (node (lf 6241820741) (lf 8191237158922709663770) (lf 6241820741) (lf 6241820741)) (lf 16980599003) (lf 136350717116456))) (node (node (node (lf 1006706695) (lf 900812295054360606) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 693629113432489992) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510338081) (lf 8191345257408394657840) (lf 6510338081) (lf 6510338081)) (lf 3211553)) (node (node (lf 14295670941) (lf 9150611975841031946284) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 10738565152) (lf 12416622761) (lf 12416622761)) (lf 136904835899593) (lf 3162479)) (node (node (lf 52231030431759) (lf 9150593984532266614870) (lf 52231030431759) (lf 52231030431759)) (node (lf 1613893) (lf 6493992582353198022670) (lf 1613893) (lf 1613893)) (lf 2056439) (lf 1008923977362178134)) (node (node (lf 125906229436549) (lf 12013830180) (lf 125906229436549) (lf 125906229436549)) (node (lf 8120885333) (lf 8560027928508030550048) (lf 8120885333) (lf 8120885333)) (lf 1153060609606975724) (lf 125356003328046))) (node (node (node (lf 92919001325703) (lf 6862999535715749363752) (lf 92919001325703) (lf 92919001325703)) (node (lf 11215908654132681343016) (lf 8707601867903835865096) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15772459235) (lf 17180917820) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 14429642887) (lf 1117002670428586030) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 11812306992) (lf 68723839311931) (lf 68723839311931)) (lf 1925347) (lf 3408255)) (node (node (lf 8191210140627843104918) (lf 882803942382665736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127556839309448) (lf 1071934784022216718) (lf 127556839309448) (lf 127556839309448)) (lf 16712114405) (lf 92369177608216)) (node (node (lf 15503515783) (lf 13154803780) (lf 15503515783) (lf 15503515783)) (node (lf 14967087323) (lf 8560172043696106668064) (lf 14967087323) (lf 14967087323)) (lf 2105473) (lf 14228717652)))) (node (node (node (node (lf 548883) (lf 7822176175558769311768) (lf 548883) (lf 548883)) (node (lf 8560118009301034107016) (lf 1071984266676387944) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139103053766813) (lf 9445795903220870905888) (lf 139103053766813) (lf 139103053766813)) (lf 17249050849)) (node (node (lf 9961593097067773902854) (lf 8412670153098246389800) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 8560280116893024223240) (lf 1482805) (lf 1482805)) (node (lf 134705543946405) (lf 140752387571806) (lf 134705543946405) (lf 134705543946405)) (lf 3342661)) (node (node (lf 837756402579759250) (lf 8412724209487914467392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 15838838892) (lf 12819325087) (lf 12819325087)) (lf 13503584176538449985582) (lf 109964250251288)) (node (node (lf 864779649745649816) (lf 122057804316766) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16040714383) (lf 8117306067439661121562) (lf 16040714383) (lf 16040714383)) (lf 8121032761) (lf 138549069316126))) (node (node (node (lf 4630814725) (lf 9150548914451132366872) (lf 4630814725) (lf 4630814725)) (node (lf 59927477755949) (lf 1071933686255829000) (lf 59927477755949) (lf 59927477755949)) (node (lf 140202833862863) (lf 1062946276330930224) (lf 140202833862863) (lf 140202833862863)) (lf 3326217)) (node (node (lf 10537345171) (lf 7084360466799689891884) (lf 10537345171) (lf 10537345171)) (node (lf 2023615) (lf 84671791071258) (lf 2023615) (lf 2023615)) (lf 57731273498665) (lf 3211615)) (node (node (lf 14832378013) (lf 1035953272043389028) (lf 14832378013) (lf 14832378013)) (node (lf 106115288670369) (lf 7231817309306648477710) (lf 106115288670369) (lf 106115288670369)) (lf 2105577) (lf 1116999922857476160)) (node (node (lf 88255274414894044227608610) (lf 1112485875318915098) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 134705007206597) (lf 129752707727386) (lf 134705007206597) (lf 134705007206597)) (lf 17114816699) (lf 13423181868))) (node (node (node (lf 10134560903) (lf 8412490003615593103390) (lf 10134560903) (lf 10134560903)) (node (lf 16040468655) (lf 8707556831907562078216) (lf 16040468655) (lf 16040468655)) (node (lf 70925010313249) (lf 8560289146082511536176) (lf 70925010313249) (lf 70925010313249)) (lf 3195173)) (node (node (lf 954862087250788484) (lf 6862999539014284247086) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526425) (lf 1071944681640542240) (lf 12953526425) (lf 12953526425)) (lf 15638012073) (lf 3391859)) (node (node (lf 88521357582479) (lf 9372063005305799114848) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940565910645915652) (lf 8117306060842591354894) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056419) (lf 1117015865977405536)) (node (node (lf 8412526037914533249156) (lf 1153019921904435236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8120885273) (lf 96767761055776) (lf 8120885273) (lf 8120885273)) (lf 1153060609204256988) (lf 102266661453876))) (node (node (node (lf 110512261243017) (lf 8412553059507934543912) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369129474381414440) (lf 8117360100739585015816) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 59930430971973) (lf 127556503011396) (lf 59930430971973) (lf 59930430971973)) (lf 3359031)) (node (node (lf 3825475609) (lf 8264979113515059462196) (lf 3825475609) (lf 3825475609)) (node (lf 35738221977629) (lf 1062946278478807088) (lf 35738221977629) (lf 35738221977629)) (lf 1639370194860933164) (lf 3309953)) (node (node (lf 1318945) (lf 1062947927477813256) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063621130) (lf 8560172033800502018062) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16980549845) (lf 13423018008)) (node (node (lf 57727112224777) (lf 1071964475467087940) (lf 57727112224777) (lf 57727112224777)) (node (lf 14967070931) (lf 120957017227296) (lf 14967070931) (lf 14967070931)) (lf 70927023808609) (lf 16913072252)))) (node (node (node (node (lf 1335429) (lf 9371702677753190219800) (lf 1335429) (lf 1335429)) (node (lf 12550774947) (lf 1153051258992459884) (lf 12550774947) (lf 12550774947)) (node (lf 1135030266232520916) (lf 8191147092427720228900) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249018049)) (node (node (lf 96217938911367) (lf 8412724196293774934056) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098979476296319140) (lf 8560289124092278980616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003056068993060733092) (lf 8707863122861712195676) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260747)) (node (node (lf 1286173) (lf 9298185939426093072448) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 1044956069225103452) (lf 17114325151) (lf 17114325151)) (lf 16040911023) (lf 1116999920173121560)) (node (node (lf 1008911880453062808) (lf 135805524869228) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15034073288) (lf 8117360110635189665818) (lf 15034073288) (lf 15034073288)) (lf 1153058410315284664) (lf 102265856147496))) (node (node (node (lf 13221568645) (lf 900812294920142876) (lf 13221568645) (lf 13221568645)) (node (lf 15906250925) (lf 7231763262812585050120) (lf 15906250925) (lf 15906250925)) (node (lf 9371954918371161194654) (lf 8707746005082144538672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260687)) (node (node (lf 14295474323) (lf 7084387488397454164012) (lf 14295474323) (lf 14295474323)) (node (lf 9076653869361316282518) (lf 999883789067599898) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1621361843598295080) (lf 3211625)) (node (node (lf 1302559) (lf 1144050658216755320) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 6493974567954688507918) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 811091) (lf 117661167542358)) (node (node (lf 95119098552483) (lf 135800423940128) (lf 95119098552483) (lf 95119098552483)) (node (lf 1098999269653364932) (lf 8707863086577828479002) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 68727732019261) (lf 138550008840236))) (node (node (node (lf 747680011046158471) (lf 8412490009113151242280) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12819226767) (lf 720650711196762120) (lf 12819226767) (lf 12819226767)) (node (lf 17248821471) (lf 1044942872669356092) (lf 17248821471) (lf 17248821471)) (lf 3457321)) (node (node (lf 10268893331) (lf 7084387489496965791790) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 882795696313892900) (lf 16711622809) (lf 16711622809)) (lf 7449976939) (lf 3539321)) (node (node (lf 87421577519247) (lf 9372081021903331885156) (lf 87421577519247) (lf 87421577519247)) (node (lf 954873085387358340) (lf 7231916388498450808846) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859763) (lf 1135033563021803622)) (node (node (lf 6912548903) (lf 1044933531652653104) (lf 6912548903) (lf 6912548903)) (node (lf 8120967193) (lf 882793492458733600) (lf 8120967193) (lf 8120967193)) (lf 141304358887647) (lf 138550948364346))) (node (node (node (lf 7379454317793297612932) (lf 8412580081105698816040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751766697) (lf 9127297032) (lf 106114751766697) (lf 106114751766697)) (node (lf 128108474425541) (lf 8191345268403510935620) (lf 128108474425541) (lf 128108474425541)) (lf 3440955)) (node (node (lf 10805780617) (lf 9371810779537410097204) (lf 10805780617) (lf 10805780617)) (node (lf 68723570810909) (lf 120955675050044) (lf 68723570810909) (lf 68723570810909)) (lf 139104127639781) (lf 13087653934)) (node (node (lf 53330676293657) (lf 135800424595488) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794243) (lf 122055320911886) (lf 1794243) (lf 1794243)) (lf 16443416757) (lf 139648178307096)) (node (node (lf 97318121824393) (lf 15839158380) (lf 97318121824393) (lf 97318121824393)) (node (lf 16846119067) (lf 130852622024736) (lf 16846119067) (lf 16846119067)) (lf 70926889590849) (lf 138553498501216)))) (node (node (node (node (lf 1597575) (lf 1117002668952191000) (lf 1597575) (lf 1597575)) (node (lf 102266259734690) (lf 792710509358350344) (lf 102266259734690) (lf 102266259734690)) (node (lf 1135030266232471708) (lf 8117450188125295378468) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3318163)) (node (node (lf 113261375897743) (lf 9150611973642008690728) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515687) (lf 8781695088973470040072) (lf 1515687) (lf 1515687)) (node (lf 13208400238713586335782) (lf 9445777921807710224476) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3277145)) (node (node (lf 51131384602653) (lf 1144030867007455316) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221944865) (lf 1062971567246245982) (lf 35738221944865) (lf 35738221944865)) (lf 1958125) (lf 1134999473395925003)) (node (node (lf 1351843) (lf 806234502782550030) (lf 1351843) (lf 1351843)) (node (lf 14430134419) (lf 8781442897289941483546) (lf 14430134419) (lf 14430134419)) (lf 8389615675) (lf 117659019165736))) (node (node (node (lf 1351813) (lf 7084333436405832597532) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 8559928836122088685576) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510338141) (lf 127555160834096) (lf 6510338141) (lf 6510338141)) (lf 3195163)) (node (node (lf 14295474329) (lf 1026930677746794540) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 738678309214519328) (lf 8120639541) (lf 8120639541)) (lf 15638257833) (lf 3244397)) (node (node (lf 34636831121423) (lf 9150548947436481200212) (lf 34636831121423) (lf 34636831121423)) (node (lf 565315) (lf 8191075022739054264334) (lf 565315) (lf 565315)) (lf 2056437) (lf 136352865214584)) (node (node (lf 99517413531813) (lf 1071955128343183392) (lf 99517413531813) (lf 99517413531813)) (node (lf 1108007568553951382) (lf 738678303845810208) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68726792364093) (lf 105564793733166))) (node (node (node (lf 1188972292462395396) (lf 7084333443002902364200) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1450033) (lf 6493992579054663139336) (lf 1450033) (lf 1450033)) (node (lf 15101304993) (lf 14898937916) (lf 15101304993) (lf 15101304993)) (lf 3244337)) (node (node (lf 10671546515) (lf 9298023799943902789678) (lf 10671546515) (lf 10671546515)) (node (lf 16845856923) (lf 1044925282899525668) (lf 16845856923) (lf 16845856923)) (lf 1941739) (lf 3441021)) (node (node (lf 122606218043535) (lf 806234502379896840) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012101) (lf 882783596854083598) (lf 15638012101) (lf 15638012101)) (lf 8389599349) (lf 1144052852273938499)) (node (node (lf 15503532199) (lf 1466428) (lf 15503532199) (lf 15503532199)) (node (lf 1794139) (lf 1062937480237908000) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302) (lf 125357211287616))) (node (node (node (lf 221195) (lf 9371810772940340330536) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 8117450172732132589576) (lf 1466419) (lf 1466419)) (node (lf 130307766132933) (lf 9445723865418042146884) (lf 130307766132933) (lf 130307766132933)) (lf 3350935)) (node (node (lf 828750302635278472) (lf 9150449853951027707962) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592303) (lf 990899679557025860) (lf 4362592303) (lf 4362592303)) (lf 16980484269) (lf 14362894422)) (node (node (lf 10625756967207516225560) (lf 12013633596) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 7449862223) (lf 8560280120191559106574) (lf 7449862223) (lf 7449862223)) (lf 974935) (lf 123155772080156)) (node (node (lf 128104447385737) (lf 1112511168515915868) (lf 128104447385737) (lf 128104447385737)) (node (lf 12839366271999406669852) (lf 8707854082677108604960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14167680482238421270592) (lf 138553766936676))))) (node (node (node (node (node (lf 548869) (lf 6641584554839210524696) (lf 548869) (lf 548869)) (node (lf 8560081976655523119240) (lf 1112516666208354398) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 123709890977949) (lf 8707908125872637149216) (lf 123709890977949) (lf 123709890977949)) (lf 141304358772929)) (node (node (lf 94568470126724) (lf 1144024267790204968) (lf 94568470126724) (lf 94568470126724)) (node (lf 1532083) (lf 129751499767816) (lf 1532083) (lf 1532083)) (node (lf 134706081079493) (lf 129757136912476) (lf 134706081079493) (lf 134706081079493)) (lf 3227973)) (node (node (lf 102815008776339) (lf 1008916280579457088) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575583) (lf 14765097052) (lf 12953575583) (lf 12953575583)) (lf 69826438291503) (lf 16913031292)) (node (node (lf 123705863954585) (lf 2023564) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695887) (lf 87971265249306) (lf 1695887) (lf 1695887)) (lf 2039929) (lf 13423067166))) (node (node (node (lf 1089541) (lf 9150539907251877609496) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 999876092217769992) (lf 1417261) (lf 1417261)) (node (lf 140202833862875) (lf 8707854084876131860516) (lf 140202833862875) (lf 140202833862875)) (lf 3227913)) (node (node (lf 1728659) (lf 900815594528817196) (lf 1728659) (lf 1728659)) (node (lf 1466519) (lf 720660612170121242) (lf 1466519) (lf 1466519)) (lf 1108016365720846502) (lf 3293533)) (node (node (lf 14832345243) (lf 1117015866312949856) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268288241696) (lf 1153052355886841966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906709681) (lf 109964250579008)) (node (node (lf 29139809902597) (lf 1062947927880466446) (lf 29139809902597) (lf 29139809902597)) (node (lf 121510330785989) (lf 8707745992987516633114) (lf 121510330785989) (lf 121510330785989)) (lf 16980598971) (lf 138549740404776))) (node (node (node (lf 1543626759) (lf 7084324430306089467934) (lf 1543626759) (lf 1543626759)) (node (lf 11879702695) (lf 7231817306008113594376) (lf 11879702695) (lf 11879702695)) (node (lf 70925010329633) (lf 8560280138883256778800) (lf 70925010329633) (lf 70925010329633)) (lf 3244321)) (node (node (lf 810733705035399300) (lf 9298185928430976794668) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 990879888347725856) (lf 12416622745) (lf 12416622745)) (lf 136904835899561) (lf 3285391)) (node (node (lf 88521357615247) (lf 9150612004428334268512) (lf 88521357615247) (lf 88521357615247)) (node (lf 1459221260487139394) (lf 738668408241160206) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2023651) (lf 1117010368419266646)) (node (node (lf 6641602578041397330052) (lf 990890335318802468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5839167513) (lf 8707601881097975398432) (lf 5839167513) (lf 5839167513)) (lf 1153060609606975708) (lf 126455514972206))) (node (node (node (lf 110511187370119) (lf 7084360464600666636328) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369121227842879528) (lf 8781388844198808289288) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15369789603) (lf 1044956066809086012) (lf 15369789603) (lf 15369789603)) (lf 3424565)) (node (node (lf 1253401) (lf 9150620984139798331438) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 990888684440748080) (lf 33539064504349) (lf 33539064504349)) (lf 2056427) (lf 3441023)) (node (node (lf 8191210140627843104910) (lf 16577003528) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 745551) (lf 107761669537806) (lf 745551) (lf 745551)) (lf 16712114389) (lf 94568200896536)) (node (node (lf 1384489) (lf 16577495108) (lf 1384489) (lf 1384489)) (node (lf 14832853203) (lf 8707745996286051516448) (lf 14832853203) (lf 14832853203)) (lf 70927023841401) (lf 14362935382)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7895963151853741735960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468579) (lf 1153049059969204328) (lf 11745468579) (lf 11745468579)) (node (lf 139103322218709) (lf 9445804910420125663264) (lf 139103322218709) (lf 139103322218709)) (lf 17249050817)) (node (node (lf 9961593105863866925062) (lf 9150539916047970631720) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 8707854069482969071624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003074085041039229124) (lf 129757942218856) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162443)) (node (node (lf 981871590655615122) (lf 9150593972437638709312) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325179) (lf 15973056622) (lf 17114325179) (lf 17114325179)) (lf 17114718443) (lf 954870333587488792)) (node (node (lf 1008894837821505688) (lf 135804585345118) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695945) (lf 8707601877799440515098) (lf 1695945) (lf 1695945)) (lf 113643749955258445950943288) (lf 94569274638376))) (node (node (node (lf 9463472261) (lf 8412724187497681911832) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 6051171642093026263048) (lf 59927477723173) (lf 59927477723173)) (node (lf 140202699612319) (lf 107763951239216) (lf 140202699612319) (lf 140202699612319)) (lf 3162383)) (node (node (lf 12147957907) (lf 9150395803058917769260) (lf 12147957907) (lf 12147957907)) (node (lf 1368215) (lf 882790198755754010) (lf 1368215) (lf 1368215)) (lf 66527500754985) (lf 3318163)) (node (node (lf 121506840682637) (lf 1117018065336205412) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695649) (lf 8559982882616152113166) (lf 141300197695649) (lf 141300197695649)) (lf 1908913) (lf 1135014321366990912)) (node (node (lf 88255274378863047984037892) (lf 806234503990509600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832804037) (lf 8191345245313766752282) (lf 14832804037) (lf 14832804037)) (lf 16846250171) (lf 123156845821996))) (node (node (node (lf 11208302727) (lf 1008916278297755678) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 8781343808202534502408) (lf 97318524477583) (lf 97318524477583)) (node (lf 8657838113) (lf 8707863098672456384560) (lf 8657838113) (lf 8657838113)) (lf 3227941)) (node (node (lf 954862087519223940) (lf 7084360467899201519662) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711688377) (lf 1153009474933358624) (lf 16711688377) (lf 16711688377)) (lf 136904835670185) (lf 3252619)) (node (node (lf 105014166282383) (lf 9372081019704308629600) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 8560027918612425900046) (lf 125908377215173) (lf 125908377215173)) (lf 2056403) (lf 1135030264486920288)) (node (node (lf 8412526040113556504708) (lf 882803945067020336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8120967253) (lf 8117360113933724549152) (lf 8120967253) (lf 8120967253)) (lf 2089087) (lf 105565196386356))) (node (node (node (lf 756688309476966532) (lf 9297996775047603634216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 8707655911099364409352) (lf 106114751783081) (lf 106114751783081)) (node (lf 59930430971941) (lf 129755526299716) (lf 59930430971941) (lf 59930430971941)) (lf 3408183)) (node (node (lf 10805780631) (lf 9297996781644673400884) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311925) (lf 1071953477733564464) (lf 68723839311925) (lf 68723839311925)) (lf 1639378441399517228) (lf 13087473688)) (node (node (lf 53328528793629) (lf 1071955126732570632) (lf 53328528793629) (lf 53328528793629)) (node (lf 1695939) (lf 8707745986390446866446) (lf 1695939) (lf 1695939)) (lf 16980549813) (lf 123155503644696)) (node (node (lf 57727649128457) (lf 1153029268759904324) (lf 57727649128457) (lf 57727649128457)) (node (lf 16846151899) (lf 122056528871456) (lf 16846151899) (lf 16846151899)) (lf 70927023808577) (lf 17047289982)))) (node (node (node (node (lf 1597573) (lf 900825488791437336) (lf 1597573) (lf 1597573)) (node (lf 15772115117) (lf 1153052358504087662) (lf 15772115117) (lf 15772115117)) (node (lf 1008927827197329564) (lf 8707655926492527198244) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17248821441)) (node (node (lf 95668115988614) (lf 9150593959243499175976) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123072213014) (lf 8707863076682223829000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003074083391570215076) (lf 8781650099156684619868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667)) (node (node (lf 33537319477275) (lf 9371981922920320254016) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581121) (lf 1062970467734618204) (lf 1581121) (lf 1581121)) (lf 17114718415) (lf 878307491728326696)) (node (node (lf 1335331) (lf 130853897338990) (lf 1335331) (lf 1335331)) (node (lf 14430150867) (lf 8191147086930162090010) (lf 14430150867) (lf 14430150867)) (lf 1121531563521933496) (lf 105564391079976))) (node (node (node (lf 1155205) (lf 7084324429206577840156) (lf 1155205) (lf 1155205)) (node (lf 11611185293) (lf 78074452492296) (lf 11611185293) (lf 11611185293)) (node (lf 9371954918371161129118) (lf 8781532981377116962864) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293455)) (node (node (lf 14295670931) (lf 9297996777246626889772) (lf 14295670931) (lf 14295670931)) (node (lf 1515577) (lf 1044919785341386778) (lf 1515577) (lf 1515577)) (lf 128108608659625) (lf 3309929)) (node (node (lf 18144022454287) (lf 1144052857240010876) (lf 18144022454287) (lf 18144022454287)) (node (lf 1153027620231053472) (lf 720654009731645454) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 811059) (lf 123158725681248)) (node (node (lf 99517145063587) (lf 1112510064977739808) (lf 99517145063587) (lf 99517145063587)) (node (lf 6376054867) (lf 8781650062872800903194) (lf 6376054867) (lf 6376054867)) (lf 70926889492573) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 9150359772062875484200) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 87970057289736) (lf 16040452239) (lf 16040452239)) (node (lf 15101321377) (lf 1071964470836232252) (lf 15101321377) (lf 15101321377)) (lf 3522857)) (node (node (lf 10671562903) (lf 9150422825756193669166) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091634) (lf 11007000612) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 7449960547) (lf 3187075)) (node (node (lf 105014032031887) (lf 98415687041032) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026930679425286276) (lf 96766553096206) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1728691) (lf 1135043453861691459)) (node (node (lf 11342766243) (lf 1062947930162167856) (lf 11342766243) (lf 11342766243)) (node (lf 1549291054145634328) (lf 10737909792) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304358756543) (lf 13423345728))) (node (node (node (lf 900812294652502150) (lf 8486367057400671240232) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879686313) (lf 990866690986704904) (lf 11879686313) (lf 11879686313)) (node (lf 130307497681093) (lf 8560280149878373056580) (lf 130307497681093) (lf 130307497681093)) (lf 3522875)) (node (node (lf 12416458905) (lf 9298167918430513791028) (lf 12416458905) (lf 12416458905)) (node (lf 95507501207548606221221916) (lf 127552744915004) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 139104127639725) (lf 13087801408)) (node (node (lf 10625612834976808796184) (lf 98417297686564) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315)) (lf 991351) (lf 105563585773596)) (node (node (lf 97318121808009) (lf 16577822828) (lf 97318121808009) (lf 97318121808009)) (node (lf 9224371956933029675162) (lf 140748226822176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889394241) (lf 139653010145376)))) (node (node (node (node (lf 1335443) (lf 1144024266716463128) (lf 1335443) (lf 1335443)) (node (lf 128654538801314) (lf 76974941241352) (lf 128654538801314) (lf 128654538801314)) (node (lf 1826911) (lf 8191237164420267802660) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 927837191354310790) (lf 9298185926231953539112) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 8781713103371979554824) (lf 1515671) (lf 1515671)) (node (lf 1108016365787996386) (lf 9445795936206219739228) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3178845)) (node (node (lf 10805813403) (lf 1008923977697722454) (lf 10805813403) (lf 10805813403)) (node (lf 70922862567473) (lf 1153043559793819742) (lf 70922862567473) (lf 70922862567473)) (lf 1958121) (lf 1135014319756378152)) (node (node (lf 1368227) (lf 98415820636174) (lf 1368227) (lf 1368227)) (node (lf 14698569875) (lf 882790193923850266) (lf 14698569875) (lf 14698569875)) (lf 8523833403) (lf 123156577386536))) (node (node (node (lf 1613957) (lf 9150449837458353291292) (lf 1613957) (lf 1613957)) (node (lf 130303739076749) (lf 8707502788712033533960) (lf 130303739076749) (lf 130303739076749)) (node (lf 70925010329693) (lf 129754184122416) (lf 70925010329693) (lf 70925010329693)) (lf 3277083)) (node (node (lf 12147957893) (lf 8412724198492798189612) (lf 12147957893) (lf 12147957893)) (node (lf 4362543145) (lf 792721504743063584) (lf 4362543145) (lf 4362543145)) (lf 16712016101) (lf 3260781)) (node (node (lf 52229017165839) (lf 8412724220483030745172) (lf 52229017165839) (lf 52229017165839)) (node (lf 1614019) (lf 8560009904213916385294) (lf 1614019) (lf 1614019)) (lf 2007267) (lf 138551888470140)) (node (node (lf 95119098552453) (lf 806241101328810020) (lf 95119098552453) (lf 95119098552453)) (node (lf 135254360342678) (lf 7231862355198526914592) (lf 135254360342678) (lf 135254360342678)) (lf 114852675792889672658288700) (lf 13423198254))) (node (node (node (lf 9740061028098481635332) (lf 8412499016312405999656) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 738665109706276872) (lf 35737416622121) (lf 35737416622121)) (node (lf 17248821409) (lf 15570108476) (lf 17248821409) (lf 17248821409)) (lf 3309873)) (node (node (lf 14429642899) (lf 1008916279371497518) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 1062939681409040420) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16040943843) (lf 3539325)) (node (node (lf 122608365592719) (lf 806241099449761800) (lf 122608365592719) (lf 122608365592719)) (node (lf 13490495625) (lf 9529950222) (lf 13490495625) (lf 13490495625)) (lf 8121131061) (lf 1144052856904466556)) (node (node (lf 11745419427) (lf 135804450734140) (lf 11745419427) (lf 11745419427)) (node (lf 6376104027) (lf 107762877497376) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230) (lf 136352327729216))) (node (node (node (lf 95118293049477) (lf 1026930677478359080) (lf 95118293049477) (lf 95118293049477)) (node (lf 434227) (lf 8707745983091911983112) (lf 434227) (lf 434227)) (node (lf 130307766132901) (lf 8560289157077627813956) (lf 130307766132901) (lf 130307766132901)) (lf 3408193)) (node (node (lf 85232590831888008332066826) (lf 9371810782835944980538) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358271) (lf 999906878811783236) (lf 8523358271) (lf 8523358271)) (lf 139104127590573) (lf 15033983072)) (node (node (lf 10625756967207516209176) (lf 16577036348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 6375989263) (lf 9445723835731228196878) (lf 6375989263) (lf 6375989263)) (lf 2040055) (lf 136349911810076)) (node (node (lf 101716705222793) (lf 1112516666074136668) (lf 101716705222793) (lf 101716705222793)) (node (lf 12839492374438441861148) (lf 8781641058972081029152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14167680482238152835136) (lf 139653278580836))))))
set_option maxRecDepth 524288 in
private def p20508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c2524469868611a21a9c33f06a50d6619f835886af0cfc1ab43bb8b0a0eea1dec58507790f062c283c086b70cfc1ad4259871a0962250c54b094134161c38d3699ff08e468244c7898e33fa66bc33f19ad085600f8215022134061188d009bcb1a143124de38462072a1adc041075a12341ad4dc787d2371a6f0c24905b634226efc231038d093e12782b48d931abc3644ddd88ea12042ac4ddb8ba214326ecc12d01ea06526ebc32d1ba9169e2d382229bab013402782b49ba70d2c66e84ec9ba300bc0404dcf95e234862368af68c5b0cfc69042018cfa18b203cc20100ef01dc00880789b9b15ac2e246cd89c6093410f466f8b7a0ffa29cc0eb089605fa0e8c2970a721b3433741c983a200540e4425980a6096404d4dcb858a031a6e4c1550569371e1f385589b0317243f04d61865e13c231ec6d90c7919266c086489a1313946b046a19a121a821aac33f06a937165608aad02322bd26e1c1ef00c1370619287d69b7f07041034dbd864a16dc3f04dbb9af61f6a6dcc33f00820d5a62ccc530b6e3162651c28719451a9635286c70d1136de1f284169b6b006404c4db38b56177a6d8c5bd09dd228645088990bda22926d7c255056936b60258dab806201ba6cfc58500a20f02559c3071b3e05a216fc287061a0b7a553caa7022e04745594aa7958e046c5534da98b7a1f82270c54d09c2128c28d4da78fc61f6c2f687de9b4b11341ff4da3850e0b7a6d0c25709c6087a6cfc29f066136762dc85bd16fd0efe2c283be9b3716e42de8c009723353c5c84d999a5205da6cbc31d04d13656075805a9b27139c2ac4d91846e363e0ce82228d671b4c35946618cfa19826c6c191031e0b341994d8b8526071a6c4c1fb01f201ba6c3c037024a02940674d859ad615626c1c46b09d9360636386289aff0cfc1ad4d7d88960ff26bdc3930fad35e60f78d7781d60182699c139088a03ac0bc406382b234ca030c063000201826bac2ab0661189e13686270d9e19726b9c3af1ae30cfc01f835a8d331b4c34c4d6f833a07326b6c6850c8935ae1a184e506f535a627384e50ab118ee31d86d70c85192e33e864a9a27161468944df89c2137c2ac4d67863a05ea6b2c1311a8d358e22e83949ac30684112453f8a7e15342e54d478072351a6afc3430ab135761f28d409ab7067410e4d59833a071a437c121010119e636c867890d321bc17088689aaf0b341984d5581ea01c26a9c1e915ad354619f835f1a41353e11b8ce29a9b00e40ce8d3e9a97012c653467b8d8e19ea6a4c22d1619351e11b80869a531b1c324422189c6089469482209a8b1b643504d4399960ffa6a0c4e306f534fe11b81c69a7b15b42e24d3b823a0ffa69cc0a50b9934de02580989a6b138c1124d33814a34c61f8810e9a5f04bc0404d2d8b0a16042184d2b833a0092250c2a50aaa128231fc6c70c7d34a60ce824080eb00d403a4d2789de0cbe21c86a686570cac19782b49a4b0a2c1448024835707a40d54d2384ae026a32fc6af0cbd348601f83af06a91b060a6814f056910e635786c0886b10e41b884348a2f0dcc1bc84328a1f145c287837a9a3f037c1de45df8b02177a68ec5a70b8918be31786d70c451a5e34b836c906315fc4184d1b8d9e189a2ccc57f059e13242cc46e38afe166235dc6d90d75058614f829b02c11b8637186e09a330f8c0a080fe9a2f0aac19c4d158c621a1636c86849063133c4184d13872e0efa688c2af02c1199e36986669a1f12f40ee84a29a1b059c14846cb8afe131c2c9466b8a9e171a30fc61f0cd50a4613f82908cab1b2c32a4d0b89fa1722368c56b0b8d059e33286d082c7058c15581669a131b643224d078ade171a336c57f0ad20b242c9446388c6128a332c6db0cc91886310866d052d194e36986528a2b078c28a84a4852b0a1414a42d785020b5a682c4dd1a01340e09681949a03067410f45cd87d6043a2e4c5cd0a7a172267fc57f0aca209a67ec56b0b9633e62a68490911f15fc67c44998ada172a249c57f111d0cee249853f09310cde19d829b066d33ee43e88730bda21e267cc2d30ace165a67bc12d075e105a67ac14b19e702940874cf180760202677c571091d181e30383090bbd33b6168820a99d703f4674c12b0d6d339e05e86b7806e0202259c68b0966187630e86b699cb08fc671c039010533866668cdf999e337635e86878d9e1a1a66dc0370262020266cc2cf0b31335e01d835699ab15fc4184cd38076020a418c2d30b3120b616582d103251ad625a86bb0db21ad211ec53d0a9e0ed2106c23d0105081e103829d0419209e16985969047208c413882d078620c2449c2d50b31223e16a8596905320a444988970786223a414c82911220f14445482987920f3c4444823904220a41e2882290430f241e7882099a315942c84ccf867a11b4015834a999b11b42764ccb8d8e1a92664c33d08e600b41a54cc7805207b402e4cc589ba0dea661c1a10ab1330607a80c68ca31a2c3578650997f09140474cbd87e20dea65dc015196932e600a8cb78476020a047c07b011d32d611980829967092c04d4cb180e601c41688204995f0b3419c46cd8db61b32656c6d70c5d32ae07982b499531b5c31d464f8d9e193a653c387013532961b98394817302b405c802499470c3c2d682de838706e40e18024837f0ddc0da81bf0049) (ReplayFast.packedGroup 6 0x22de5b7846f16d9030606080b1004922d61de83d291631b5c456c0411afd22ae45588bb11620b8445b48ab915622d417488ac91570b9417788aa81ab036406a80249d4f37540124ea5933a01144ae4af9825a10722becca9195a0dfc2be4ae1808a288a4a0c94115c12b765698af9124308a456f491f95ba11cc590481d808a022a40dc311061a34d240cc819123e206c1e4881c923f0f341e589269033247c40c83d512413a8e251887e95a708ac1168ad29cdb157c7364945808a29aa4a0c22f15a124f601e80c692730a9c02a8d24904711b423789c287a7208c1e9893907960f1c4a04939927a0f444a243d387a612741e689388a1b143407f4ea186f2042c11240e181c2035c0384e9f822a031a74ecccb08053a6e1c383949d3317442124e9787e2052c2194e9584763a4e26e8222865b1a9420040f781ee0cb40ca4e91874a3a3e1a486a507f9382e07a803106520cb47118dd50146382a303c1470131178e0e381cb097e19b2267c4cf0bc510ae2d0842b0c0d16960128d2503be0ad22d1c5a30b4a0dea498c0110036073a447c14f01390d66263888f06b124be2718d00925b0c0c6d1450f8a1e1772440c10105bd21fe4968883110212ac43f492d925e12c4257892c925f24c4256892e9d1b0f941c4837a9d170c542f046698c361ae4277420d8072083228bc3730a2e10c418a85dc8cab19543344e699cd233ca744c0370262021a374c3b30dd137d61f8812519e5188e6fa86229d0f0db4742cccb07f533d608f8cf49d070f843384e81995a1962328c65105b1374e19e846d1ba51bb601586ec82e31af43618d1b0c9e19840d7826d001605c402c4e1d89c6387202ec00b00b939be1d28e6e9cff19440d74e7d805639ee1d28e799afa1a941a44e778402017273ac15d013139761f78e5c9ccb0fbc1f68e649ce700b4239834a9c7735f434f86a319521a1c07f8003069138ae0758e3a86c30d847154e71848a0242737ce6f069132fe1c08cbe9cdf1a94703444d8b6e11342014e6d857a15da735c419082e15b42d185588b5b105c1d18348861f16b418785dc9cd30c340884e6787ea0fcc732c477090e1562731c6310d763952730ce07011a397e31c86a89cbb139c1bd4e5b826e1b1271dc0451c7539661f08d7d874a35f272bc0e30781395626a84ec9ca7012c6594e5187ca3312727c37d0c35093e04c824f0135384e0ce8e129b5f094c6d74e4d82ba057c15a424f8622093a1cec39d077d381e2208e069c97049c724c0a50221391e1f28414837706ec0124e4585360592721c13907c603fa720c05100a60ad26e4c1571b9118ee1f0813701fe18ec0bc463f87c204dc31f80fe9c7f03e46ea4e3d8036073271dc13f088a023471cc1791c6f34a431a4e358c4632b4046c37f027e02326f1c19d1bc538ce16380fc8d5f03ac3574cbd89c632f2718c43f07f538be11f8039010d38b611d808688d318bc02e41a1834211a2068c56901a138ae23e8d0e9c530b2c1024e2786fe05040484575818e15d40644d2380960e361c68d229c4b0b1414a4e23818e03242ba82949c43068424a4e1f8c3a12d270ec25704491ab633886ac9c370cfc1bd4e1987ea0b740884e17807e0d5a70acd370c5e0162068c2c90a95032e06880130195384e11c81ca9c230fa41f58da2846b137411a821e9c1f0fcc2ac4e0d891635ca705c1f500dd382604c80510569149e29384949a6f0e0469b4e0787be0ff2655c0fb195537a61ef8de89c0b11c416c4e03817a0d52700c30b1b45330e08283f307ea330c11145c78ada171a6ffc02b0d0e1bb26fec4ed0d7a1a1c16c4dfb8b620b7a6fcc2b51bef037407080249beb32b4046463f8c7e18d40464df38b6e13ca6f8c01900e11b3611986cc997b0e2465e4def9b4634226f6c3551bd715c42484de9887a0ff26f3c5b709dd375e01481e900b936ae6ea806e9a7f08cc6694d37808a32fa68fc11f19e5346619386730cfd2086125809c8ddb0e941a446e98756156233bc6770dd11b6e27786d986d60ffa340c11f0d011b5e23d848d0ab103ce07981f4801b32a41f080ff001a186a369c03303ee01ba367c3291bad1b1e07a8daa8d8b011404640ef81de03dc15a46af808a016a355c373043d1a0605280c88cfb0f9c1f4847b0ab115f60a0857d0a1b002404641ff89aa091428641f583ea07fc15a458f807234fa270c54509c115f603e8d18893b0f54410434d8af612721a4c33d06910d2e19e834c868f0cf41a342d9867a0d2a140c28105b10ee62be83b88aef15dc2c745d38af2174a07fc07d01fd024603d8090851f09fc147408b80f6022a049c07b0125023603d808c8cef1a0433b46578d02195a14bc6d3052d18e633e86388ce31b64338400f8db2003a326c6d90c9919ce36d86728d3b1abc376469b8d8e1a7234ac6cf0d35186e36b861a8d271b5c36246918dae1aaa1b6c69506d91a3e349836c8ce31a441b6461b8d1e0db214bc671052d003e30d800e9a1f00d41ab45998c2a16622c1c5831a1d33661ce8d1e8d970b4c36545158b061452231c58308c5181e2c08606912715fc4494cd18afe3342413c57f19b1178e2bf88268bb716042ed45e18b02178a2eec5810bb90e861a083a08b2f15fc2cb45938afe164a2c8c57f0b2116562c085e08a9715fc2ca44a38b06128a253c583094d127e2c1849e894b)) (q (ReplayFast.packedGroup 6 0x10627bbc4d509d5016e022805a9eeb0d8c7664f738462088a03cc36301ea01e27a6c4731e9a33227b8c4d519c13696241856f039115e62db8da48a1315e42bd85089e6700c40704d93824e3cca684c2251a12364a723c4511c8d3dbe26a8ccc9eaf028c7ab41e383c61292787c4e7043d21be787886e9edb0cb46644f69874a3da27b5c3a507c2046c2de8f69865a1bb27b3c6830dd9186e1be861a9ecb0cbc2794f0f8022004c0a381211e1d3d866648473045e3d822c2c5850b0210d27b1c22d0b7a13ca7b0c5bd1e993d7e2de811b07fd3d760ec82049eb70c1419942d985b233742784f3b89aa371273fc5bd1e7501760158cc908e608ac0f4868d1cfe080402e4669845a16f43344e9d9d3a1a227acc1a10ab13d5e05281649eab1a143764f538d1a08046bb417f822e05fa277c4d509dd1b6e11685bd023a1b6a7a8c131083539260928e489e9f07bc5904ed184ae3b427a2c4d51bf93ae607c8f449953000c6548eb89cf30e941f081191cf13d36345843909e53d2e2398e7e978b11cc2368bc49e930bbc0b34f4188e63d02054c0a9004937f60168473045637f2791c285051207326c4c2850512150c2aa848f039907ce0fd81f3056905760ae8d891e453d1e06b82b49e8b0a4c49e4d97845a365a083c025014636ba04bc09b06de0dcc1c58025044a025c06e81069e8704e479f4f4189aa37f271dc3a507c2046471d4f239e4605920aec033009605747a04d898066012c6c48dc89b1700cc0fd8d8a9e83362415a4f3f822e359a6d8c22d1b613cf66fd82249e6b0f8479a4f3b82fe1a84201466989aa19a279ccd1b1e093cde69384f29e6b04641fe4f3387d6106a798c43909e1349e798826c8cdf19bc2de8d269e631aec32d4f2f814a0494064461b80fa186a77dc3f11df513b6239822b09d93cb6735837a9e570c1c1984107861a041c0b24f29823a110433786a11acd392e1f58e4a9ceb012c0198d24838b012c1b241bb838a06ea6dac0511ce9093e029824e9b5b03d46d6461b87c6186a2e6c1c9126209c404d41238246051c6da85cc9e4f06747924e0f87ea383a792c2231c02087a710c03d039d0f6e2c583da9c130e2c0a8809c852b15cc14a46c18a7a153424a42838d82382213fc58501c60ad20d8c28304fe06c2328c4dd0446363c71041b18ca206c26edc37d1bb53c8e0788dac9ca70e1c7294e7f805a39fa68fc11f1a3d0bfe2f482fe8c7f046431f4cc386f2330a31dc1190c75003603e800c9e4300ac6ca41ab805206aa0b3c2bd02cd054e22c81529c0b00b47024f1384723c4a2cbc3010b2d363e26e8d8e9e3f00ec1aa41a189ca068206dc0db1a2533662c28cd88d971594365480390061f8c2fa88049e3b0c1412d4f1b83fa01da78cc573091d05ee0188d5501ea047c07986cf02f51a0601880f50d010ca60a4832903213c5e01d80869a73049c69c4f1586be343a0d5c28304fe06aa079cf1500e203cc0394f15809e013465581f500ed35560188d549e2700cc0fe819d08fe072a788c23b1d793c3e087837101313c361d28de8815f02bc012408d808a02326afc3411abd38d60228e351b2939de0f78e77199d3c2e09280629e13159c2c84f079a8a1aec1fe836b09d93c1602c800b035d3c0e19f8d40890b0d742428db886a711ac1a94cf587e233d2780c35d08fa0d5a77fc4dd043d37ee0858dfa9cff39fc16c4efd8466021277dc0a5022539de73b868c9df30d743164ed7872e0eea727c18700e137161ef8e4e954f00fc1aa46df87063b5a070c04b1a0a03846a541678dbe059c736410d814a0432497c24d125d1b865538dc48aef0b042bb44cf8ace133a148c5610521132e2658cd48dbf157c147467f858619962b782948c3f158c2c845d38b36174a193c11901150bfe2cd82ff0cc6199430f86e10cfe1b7c2e98327088216fa2cbc59f0ba515a62b48596808f011c02482968b2f0b242cb4ef786821dea77ac6ff00493bce3ed85990fe50386188807100e6038407c81d905693bc62b3849282a7175c0a984369ddf081403b4eed9126335403b46b18c721ac2775c831112601ba774c0911d0209a22fec31f0b7617f2773c071099a01ba234c4691a6d3b961f2838308a210da771c1250d6d3b8609280869dbf03ac02c4edd9a6e091476dce8104cd3b6618e85389daf115c1ca4ed58c1e0652769c3930f3d3b46271851a9d9f0b6c10e46ab89820cea311c2330d55016e311805a9d9b03d403b4d1f814a347c1f985cd0aea0ed40644ecb8ba21fba764c5f112113b1e119818c9d8b00cc6f14ec3893e12942a68d091ad60aa41f88da29d8300bc65a4ebf87261fca75ec02f0105063601b808282f705240c6408b826e05ec32286430c7a32b4048808b06ce002407f4ebb823a359a6c7c2391b1d1aae125808300220054355809a9d730f8408c80fe8cdf047422083df0cdd3ade22883949d6b0d2435283fa874302640c9805100a60caa055c0ab07413ace3518bdd8d0e0d1a40dc81b02d11dfe5ee877e9d6300ec6bf4eaf9ade0902756c02b0d5d30b6227844318052f76190831f17a51dfe5ee832518591dee06d83be85570aac14d80fc8ef31dfc3bc83c50ef53aae1c183949d5300f4066801f039938f671e806e969f09141334b49870e026245dc40f0ada170a45bc8b716922d3c2368b50916f22dc23884731701) (q (ReplayFast.packedGroup 6 0x31e241ac835095e21024aac5ed0be62552802c5e71135254e2f38c649183214c25888c0914717a4451495192a625442f48946a00709e410f4097833e014c04b42d9823a08bc2de82d892ff25d44c5811d12fd40062e8894e9693014c5a4429587861bf20edcb01045a2bc20ddcae9045a2c7205fc1bb052902be05f80ae83af076c0eb4e238b1624ca6e5c0770026372c71144f789ee17227a8c58b0b6e252a27fc4550a65114e1f2833f026235cc1d784ff082e3d4422985a31b993e4e09f8f929f5314a463042c5827e39c20dec1bd0589075e0eb80249b3f16a42ed45d783b2096a0d9c5d7062210da0d6cd9f013100160d980050359311e2d88f249827311c6098fa914c1311e8008c4703d22a32800c1eb03da29b2759cce71e3d350e19f836487830f045f24cf98a7a33e22a9c5530a9a0fda278cd450d7613c24b5c96b0d7d2f161a28bc50782301a66cc3a51d66100a16cccc905b21a241b58d4285b300b416c43c187822f1c2388be6878311b42378bbe85fb0bec17e87ba81cb336401280e5078139de0d48c249c3714c429786e291df00ac73b463b99d22fda0bcc6bd1ca9000e08c863b026e000c0bc86490d5d10ce1c1845702a236d404e843311de0efa27ac3e51ae60ebc19f83831c8e386c2b585a309ea17127ffc2ab1f3d3f9626e8f269cdb0fd41f98ddc9a1b04946a348ef8a9e0fb47f28436886710cc21a83ef1fc90b16162866485e30a1416282b485d7157c6868e6c85c70b8c17882eb11dd3ff614e82af01f93dce7b98fc383d23ea60f78c249ee729e40f58a5e922317bc488418383063caa0ffc38103fd3c0e1c28f029cd30294734442d80823f0a180c30108593abe4788fa8873b06747b940df81be0e72735c3791cd53a3e2d4837a9b4b18743154d7d8ade3abc6d24ca9826e112c1d283e11afa3a3c654869e9df70eac6ee400980123c82711c0770026388c0de80c685b7115462e415b82b60b6c77d45a78b4e14027fdc55309213fe611581ae9fef335c6df87989feb00ec7804f559a6e3d543184ff3846e3af27f8c5b70fd93fbe1928c649fdb33447848d708c5f18bc6e14feb870e0e342718257003600741bd809d1bf634d2738c3811ce13fa61af83949b33366431a4fe788223c7a091c387024506de0db8e249be316dc2de8c648027004c6f84e4f9a0a012c7274fe58a320c4c2ee4fe385760a3a00ac01b002a01ca56fc30b044524462f385ed122109be13782cb1eb5247e56f891e9fc32b7c637846f15a92b7e236847115bd3b6e76d808e9ebb09c47ae4f879f0e18ca7efc3eb024e105a7eec31d1dd1364e1d18d929fb711ac75844ff9d623c5c27f841a89cb00d468783550ae213927ecc1351be938b601b8e2c825700dc0958e2c9faf32b465f4fd586be1b7a7e9c4dd09cb13942484fd1871605647db821101393d2626a8db09d6f0e0c75b4d958dda00ac0228d950d19357619f83891ab93d0e2358d709ccb399470d4eb9888a3d0a36cc23b031913c636c84f0820f067408346558bea3d22147c28f0caa07c2695c4bf19a1066e0528eb90a923f4411e80331baa34ac06180f1056a07cc0cd81cd004a15c46af4d2b814a15247e8823d0aea357c69545498a7615227e8c5570a860ed27e7c48b1e29036606b80d901313f362f387e08b3f026c1888098885b167c16b4427885a109c1bd463f808a04dc31f800300b53e460188285051603d47c84cc1806233027e0c3f1050e0a2c7e04fcb85120a1401e81cc9f7b0a941518fbc9f93090c122806a9f8f13ec7494fc5850e363a7e1c289050a122c0e64fc18296044a7dfc4dd1f053ef626e825b1f05284614482871c3901ae14482871a6a2842032c06b00ca0092740c9f103d62712131ce8104c53eee1138e9385120a1c7494faf846e3e8e15282a305120a1c10e822309c6096a3e9c287050a1f3e3e787d305d21f8274ac96f03d2272a480c289050e3a5247dc33f00763492126c289050e093247bc1f71f4523c60258fae91db0a1c14288f111da240417088f691db0a1c14282e505de23b2478c287050a23c447d82e912213ee606482c7019d18062c586009f6704747d94fb782b23bea2bcc3e1023215e2410c15910413ed62db8f769f6716f42014fb1824a33c27d7c33f006a34927d6ccf1006201c405e8f1e9067253444988329f57003434f4fa9806a0d7c0704fa788de3e827d2c54f0b8936d61c58db4846b092c11a4fa380663e3a7d0c8c310aa12bc4624a139422284c15a466b8a8219aa7cfc0d702c93e761d480a701913e6e22483da9d9f09247674f9987260f4a7cbc58b0ff5382e2d281e10569169e2d38f248d9f03d43678e0a9f2b03ac5f94f9386fe016a6dbc4511b6d3e4608f80c69d4f03c46d54d95840236522a4c54907693a661c083e302823a622b9c345046207dc0198f8f12d206740e38d8b0ae6123c2a383430a9a1194792821f014a09247534e3f806201cc71f80769f1f0a1414481c69f1b0e2c0ac80989f1703440e44f8988aa2fe27c3cd1b1e4109361268d3482cf179c0b34da78b9e369c2f785f10fe53e1620985ca9f070a1c14482249f0313546e94f679b8a3d9a7bfc47308da30927bec1e704f50b6623982d89ef725244a885f912293b162db84ee86db0db44b5cccb080125a60fb8ec48da725ac4b482b48d9f1b3c3694f7988ba) (ReplayFast.packedGroup 6 0x3efc4d341a7834a059c00782a50546093412d8299054e069c0f780450ff23efc50941a7834a059c00784a9054a0a8c126825b0aa2150c14c896f12da091429485dd0b2625c40df83930f861f242f687ca834b059c007824d034a25cc4ab81ef008a1fe44fc41a582ce003c0348faf0952093480d89a3034a11bc4e58ea50ff1069627484a90a861554248901b0f41059e152824d0aaa129a007c24d054a0a8c14c82a7001e059c2968a0d134a1b4c1228381008a3b6c80d8faf1321059e0078069054a0a8c126825b0532059c7de853309820d7419981f1034a25bc12281a6834b150c2a885c5034a251c50b41a5808a09143fc81a504d207a40e941f19352269c4d084d51bfa3f2c4ce41d39a6e18c431b86bb0d92074c4e689c9064a3b140ff89af138e17c422e87c283a7074c26a81ff03e226646c187d483e317ac27741d3942a0c7c63041678546093400782a504b6059c50689a5048a1efa0b3c2a30aa20934034854305320a24142852502ce074c1228fc9142e07c44cb858f1d2a0ccc2e289e30b7221ea0f8c31f13c5074e15282a3049a096c3df41a792da25c42a8854305460a644b083330b8a257a0d2c045054615442ee82a505320a9c32d86590d7632b469b881d011e284c50b813506d20dfc6f38a091dca28020b3c2a305320ccc29285510a861ffa007c069054a0a8c126825b0aa20a24143816703a627c429685250bba089400789ab06c63294292852d06c615542a8854301a6134424b803506aa22ec3eb87ed0bd6200a007c2a30aa217741b182a504b6003c15d40d38a860a642a5400f848a01ec02b85550a8609f414382850f7a01dc3dc87c70f761f2c3c886f3057e0bf4170857b03aa0c0433a8653008e0a5c0f88cbf0352069c0d286310f8a003c24b80d3006a0d5406d87c085770dcc1b18a17057637044de42bb942e0a8c15382a50532284c1b185510a86358c2e18ff11401074e03482a50546093412d829913e20d8c296833900ee062c6528f8282cf015c03482a50546093412d8299006624047c784fb02ce28344d28d8913c209141af83550576074c766833085770a1c142828f8f720b843dd41d38aa2150c1438285119e235417482e711ba3e1441e416783460a94151825b0aa2150c14c8287050a14b425f83330b8a059c0e9885d119e235446d88dd0576158425e41d3850e0a1416082bf051e234c46c88eb11d20b842af81d2851f0afc14382850aba239c46b88d103aa0b942b0828e8abb0a1c14285f50caa319417288cc8583216c430865510c5059e0b3825f093a278c122899e82cf0a8c2a885dd050e0a140b3891911ea246c47f891710fa0b042ae84bd85d2074e0ea828e82cf059c3f081d3050e0a1425e88f311fa0aec2b082e9051d12f62ae88430bce195c36a857682cf0a1c142886710d621e443d82e902cd01a614c82a5097a08141438d8f00d106fe47188a711ca13ec25588e080d3093414c82a5097a082c10282a304b626cc03481be936712f414c82a5040a26cc0e08fa2936709340f384bd05320a9410589f113a23c544d989e513ea3dbc36189a30cc22d3a4d9cf15054a0a8c14c82a7142627b423687e8928f251c4f1495f863e16e446e47ff8b8a40623fcc24507023b6a25ec24d097a130c266852d0a4a1fe40fe82a50546096c1538055037f0a24143828b1f4606fc11247f9854a0a641018f15054615442ee825b054e1fe450989cb13da11cc3f447f98f8a27d44f2847313891f163fc87c50a0e1ffa25ec4bd094124060198f2290d30a141458cc090cb27040f4896085d70af4175449d850e0a144348287050a0b941778864849b2614480824d09391fee18f83251365128e23989e8893b14843fd851f130a257c24e85510a861714810449d8aaa0a9425182990a86164c105849d0faa1fc680d87a2893b0a64152820b0a86164c2aa84a30aa20a8c2ab82a7091e0ccc2e28a1103de273c3d28393069e1fc467583bf093928464b8894712c1273e66981ef1fed257e28f89d50ff6257c2aa82a509460a642a185210b26082c4c282a71422015447d848f0faa1e8c0f689be8ff7261428f85550a860a647f385230a3a148480f89d713aa164c621848f139e11b47cb44af90461fe43d887fb04ee12bc3d146f58dea3b6c0218d249fcf155428f82a5130a128c2a1851d0a42407c2478ff304ba0a6415282050a86164c2a882a30666171481087a303d63f9c4a389c0a043097414c82a30666283c4a389e0a03f3af42aa85431e2a0d7c24881c11d6601da80ec3210fa53f9e50781eb13993d360198d8906be3b323d1c7a50f4612ac3d049159e9a162c2d98950920737447f4835f1fcd23e648a88f905c2240a80dcfc3054a0a8c14c82a70da607ac4ae47d580723c8a3e8c7d105c21f5280cc9ab133e251e18f87d2921b24342fa8946a02f013c03947f18f3e12bc3f8501585520812809c36306be0cea808c5e70f51149e2938496a01f0c141398338a01b0d5424a424f8562093a50eca1d15d607b4568500b889210f458f5009879e1c12803c3bf07da10da751c611066d03f602b80fc90870b040e981f08963216425888c8906b20d44214e3f89523a8a6adc3eb08292e166ad8b8517c2045c5d14d5b98a62e7c08c8bd4970b047408d8b8483eb07d471f4c598462356a420c84118b23182420c5bb0b72)))) (q (q (ReplayFast.packedGroup 6 0x14c42c9824d094201fc27485d10bce17b4097899110fe0e4c460412f8532150c2c985511f42231c45f8a0508a2170a035c07f001e09342aa85510a860a8c14c812f0a5e14ac29884a10bba164c03588f71d7a124478a899313f6060c46188c9118a141c2f788a904e622e2035c00f0a5601ac119899280d7003c2a185310a5615442e2800f0a5e0614097852b0a8615542488f15030614c412689fb04ee09e414c8593054615442ee82a5034e01ac1c98e3f13c101ae7bd806b1219069e097800f0a5614bc2a18555030a124478a827704f2093425082990a62164c15185510bba069c411887f072623b403589fa834f0a1c1428a0f184a16e40df88f88307208c0df8c24825f060c0978041001e0a241438185034b3e3c0c3c27104390616118800e825f003c295812f1326003c297812f132204bc03f84d5030a33844c04185825e255a0c1c00f0a5604bc4c9800f0a5e0a6412684a10a8614c42c9852b0aaa12440978183095e26420c1c03f067e0a9449c412f825e34fc007412f801e14bc034c00f049a15542a88543054a0a8c14c84a1025e25944f4852b0a62083424789eb0bba164c4f7820913863e9c43f81ed04f20e4c034412f801e15542a181850346149c29582a5053206140d18209005a150c09785930546154412685dd094201fc00781a508e221fc7d08f81072609e40c38a150b8a07b40c141a5805a3d045054185801e14ac0d28185041a30920d2c20d1391061e295896c830b01fc00784d519c208344ae412f8a62003a03fc00f049a15442a182a3053214bc29585310bba164c50b807f025e06140c3823105460a9c1528299142628342aa85430922272c78a846f122a27b20c3c2a3054e0a9414c8a13141a12842aa854311ee12447d389ca830b0934007807f04ee3af44cb412f80fe003c29782990a860a8c15382a5049a14ac5098a0d0aaa0e4c097827703ee12444e5846f117904be126800f0a5614c4297839300fe285c14c85430b26283425085550aa221fc24888f71e9a09e44de89e30b8a407203fc24d001e14c429782990a86164c2958a0d09421554144828500fe0e4c0c2887f092204bc2474185801e0a24143818480ff09344b7800f05120a1c03f818584e209dc10e407f849a003c2978a0d00fe07b44e5820d132d04be0208dde80ff09340078531142e14bc14c85430b260a8c2a885dd0a5601fc13c885310b217b442b407f942e0a8c2a885dd0a8601a62e28182801f0a6403f85290a4a150c2c9824d094227441528287001e363c749820509f613f481080310fe1003e14c82a300fe14a409783390a4a150c2c98551049a17744e8800f0aaa01a4478804b1f8a12546928e930e0213f40d28a0f13de11c44e6406985320a8c03f8529025e0ce429285430b26154412685dd09422744152820b00d2406c0c2839303a61e8c14c85430b2626e4507832519f506164e8807f0a4a0a64152820b00d2406c29485430b26061427d8850830b15541528202825f01fc29282990a8614a42c9800f070e0a942ab8287025e358c0d3820b030a02640088d8f1d26097c27d8357076906161c383950dbe358c2a88557050a0a2c0a38185030e0fdc0f880c684bf15542a182a5201a080e71f89f083e3005c66241a7870e0e5415282991a0a3f140c38eee825f003c03f852505320a940978fc5040a36b2097c557054e003c03f812f077a0e4c29282990a8614a42c989d1054a082c1b2842d2036074c0d383511051074e7e3807e834f003c03f85251a8634941b283930a520a8c14c8d7f1f7e02541998d8d017a064a034c0691e45060e67d88a10bd617d42fb894c825f14a421940d386c60e5203fc985031a1adc126800f13a20a646a783870aa20a8c2ab82a700fe00740c1809d04260dec0698331066621bc22f812f0c0a0fdc1df843481a7069c152824d001e274406982990406074c3e988650f2d074e0d382a5049a003c4e880d30532080c4ee831f093a406c2968a1103d227320d3c5510a8610342e54183849a003c4e88d4f00fe0a942aa84a701a60a6410185510a860a8c04a8183034e14b42ee85c503a607c424e8c6519d21fea0f8c287050a097c147886483a7074c3e9886483a70a1c142885d10d621dc433887d10f6141c17489e2834f406c3cb901b050e0a143ca879305c2277203fc07f054a034c14c8203070e15542a188fb0132349424b81830e02069c296901b0de1069e0d381f108e625b463081d3142907c64f7896513b6074e18f81e90e2d069e2a185510b8a27244e089cd063e16e439740d38aaa15442a182a305323414478804b1d7a00bc6e881831a4a08dc24b8701034e27244118c250a5a3b9c2ee89cd0b8a060406981a4834f069c0df8a0b08e231ba0dfc8230945069e2a88543054614b477385dd0b8a060406981a5142a11cc4f741a58ff61cb439785e70e61059e6a789be80d725544a8400f801e2742034c4fb1f1d003e007824d054a0a8c12d8fbf13e9003e126806902ce003c0d289a300d612a415282a304b613a40d38381130a00bc37a8e811b120d7c3df41a789d212a415282a304b6069c4cb802f1ba236241af8355017a01da0d3c4e9095215542a18491139607ac237885e80d712a415282a304b60a2414382451f7e089403584d3132e407c7d789ed1bfa272a0d2c2a50546093412d81a5034e) (ReplayFast.packedGroup 6 0xbaa267c73d079a1cd21bac29f055e082a1b7c12f06de0e5430384cf0c060dd2267c68f099e1b34388867f0e1d1b36366867f07961d0a366c74507a21d02347c6cd0d1e1d141ea87468d9b1c4c38a83c90e210dd61ba834106de0eec071c3bf01c610da303c36f072a167430346cb80ae0d92347c3cd07961d3233fc3c707861c4a33ec30b1b1d180e30186578046005c00e80210c75167626686f885af167417d82e505ad18ee2e58ef48c0f01b46a145f5958e16f4560451786f2145a2f9c8690d9d0a5e1a08296812f094c04b45e39c9e3a6a2e6c3870c0d163e01b8f2e8803158c20044a186be1282097c5b3025d144e138868e82bb36b40ae44bf823232a20d8c02d036105ee7c8817a86071c1c097c593025e1a5c0118017003a008438285f31de904be09785990df104be09784bf060604bc33e44bf8b2604bc33f44b982822e1a181c72b06060b5439384c90dc50c0e385830307a21ca2181c5e30e4d07361618303066904be2c9812f0bd61c1a097c593062e04bc2e6812f0b260e4c31d412f897e04bc39f84c50b1d04be25f812f09921cfa097c4bf0ebe12e43aa866d0e7e20c439287530046005c38f81cd025d12e625c85128bc7132478444bf8bea164c2fb86970cae132c36585e30e921b3425f46cb89921cda2f1c46b0e36008c00b866d0a260734391812f0e9512fe36584bf0bc51b3627d86cc8b070d0c39d85830e31163e2c78d428dab16042d0800f1abd0ed619f834107691b4e2b78d1c8d9b0d0c19f8565097e123a34bc3930df11a3e18985190bad19fe39685f30e5619f61c987268beb17d42c9467584f20cda1bbc67f018d087e13c8377004609cc10f45138686144a333c4c90df1195e32b875f0be21d3a32bc5f70bd61d4231dc63b0eb217e43a746558cda3c2444980cc8ca7194c614832517a9194e18f8321179517d62fa87048c7717d42fb874c844b0ddc0118f5b06660c0c11245138a26127a302c5810b42357a255c4ab0e7108a65788ae304522b522f1c343067e008c00b85e30aca1252255c4ab0e791736393873d0bea1cfa2c9c5931621172e1a0870507aa0f24377877b0df9164e2e585930b9a0cdc37b45cd8b963194621831d0c75172e00b8cb48b7f07bc13b459399d22c422c7c017003a3baa2b5c56b091d15de8048ef4809b01341df4567853e345a2afc3e5067e0eb41d384a28abb15047d245579c6e359a200c60b034d0b4678f8cd7074611ac7b28400830f0b440c345558826171a054c04d015115465ee868e8a970e641da4305860e0c1404e45278d5a1092268c93509a224aa287c4130931141e0188dca86630b2c13a833089a30f3c1ea83c9123a207c06d8922897b0b0c19844b187ca1062257c567034d129e747850e813f390404f44a58b7e1b74333829082c3058479544a39cba3612250c03506a90dc61b88394893b0f8408d822f1eca0ffa248c3a51d69061e0ec818688d311c40f5858b0407080c1a5443f9ae633dc1ad867c88370fa42d1841a885b33447848d7e881b130c29941e5894a14540f28ca6877b371c79643739bca370a1b4c94d129e17d4489435386060c1469a435186d613aa17ec3df0b6e38c20cfc19f04a63bfa173c1e9005209da170c5a31a790aa6154829b041504a60948efc85830e8c1a942bf845607a476e42bb824a38b2142c1d9050a082a151c227159631841148ce3178d0a5e1c183ed06f50a3e0f78edc8517167c0b24289808a23ba142c29b04b509f62de86ed074a3a7213bc04508d1097e01f8f00849b0f7c6f985b7087e08d674286be8467130c3cc42098b16080e70f868a83e332ec36641d3846a092c00d8ca6837f0d741ab4107807a041a0d3c2cf0b2506961888df8830f0c447a34075806a075c03a418387463f6a034c06913a1059e26a83810d2d01fe2de8cd8807334fc4c2400f801e01a401c818713ae01fc4df822f185501fe007822705120a1471080690072059c4ea800f044e0a2414284c3007a071a01cc00f044e3a4c01c800f00fe08ac11689c080ff00e40078185139100e600782271d26060c03f800f044e0a2414280390986388201cc00f044e0a2414281c70072261203fc069001e089c1528299041601fa0c1c1a302ce003c11380331f1e07f40c38a0b034e26420b3c4a900d2003c11382a505320a241438183030e06940b381a712ee3e8c111807f06ee39d410541a7801e08b40348227054a0a6475e820b00fe27020b3c06902ce25e20d2c069001e089c15282991392264c03f8ebd0415061e7dd800e8307003c1138e9300d2003c0c189d7030b08a4630418380d2003c035c22f045630aa034c00f0a563b1c03581a300d2264a035c52f0a56003c1138289050e01ac0c189c880d714ac297800f044e0a24143806b0307061c03fc5550a860a2414281c703920104247406b9d8e003c034c977045e25f2007c069001e14ac4fa4069801e14bc03489850466003a034c00f00d6394c03f8cd300d101fe274800f0aaa150c144828700fe12442478041034901fe14c8543001e14c42c9806b070e09342508e53054a0a142e68209030601fc5078fa71399060e4628857115e232c097c4ad1ced01fe007806b1ca60a9414c8387050a173410482a30aa2093429885dd00fe23244598859096239da03fc00f00d6394c1528299070e0a142e682090a86)) (q (ReplayFast.packedGroup 6 0xa9a0b4c3eb007a049c7348168854f0dfc1f181170a1a3cfa010c4d500410a9615382a500aa158239fc2770c62001c338472f867a1cbc69b4715874a39cc35287148e7b28f42378a2e8e7707ac2378ff8835b395c0d641d79f86075a39cc5411ff51cde09f8f2883bb118c0ee90168e2b0f7c21e85bd07f50b7616e87148e6b31fc2378c1e8e6704dc79f4731874e35a2397c63902cd149e1f181390a4d1cb66cf85db0b560dea358cd450dd5024e1c081411d321ac404947218d623a6233eccff071319f42eb406b84ba01aa181c56307110bae7e1830284eb0f94175402384ea008a1cfc287073d10ae1bc872086230de4215424f854a093a0aec31102b9078e0f18ec280eb013c03a416780f6059a127c2af049d0f065e283c082d7164c0b5472b95e6046c558472985420ac4105439f8b620e7c2ac472785860722392c1ef15c91346268872512223b2238cc7190fd91c9649589290bce249a17cc2f916d62f8c09b8ba485f30be459c813916591c8e69583408e4316c4793434190060d047e687de8e3f1e9c80887a48e3722848028896862b0c54184471785ca1c5a38cc7eb0bce1fba1b4c3691222252c2f5890e8e2f1c4c6324715814a383c08847139b4e200a388ce0f02650b963e787d105ca0bbc3e6470f833a08e40e742e3862e0b8c455470d874a0cb2382c70510e51c2e7e18bd08e1300dc77047078dda37946eb4705913217ac44d47038016375a380c6e91ae10a2e14580988c8700b473c450d8c8a190c31e8cad0a191bf637e82b48dff00c437a4681866e211a2c1cdd50de9075e2c18a288337075c1024149806603d4340811f1a3e05240cd46fd80623a9a25cc02d1cf50be609f84b8851b0a3417c44958d82154c1fb85410929160e2c181eb14351bee733837a8df307b460b46f79ee630aa2c1cfc3143906460c881870329027e2c1809e8deb029401246f3826a04dc69c8ab48de306742c946ef8dd20d5236ec5bb18c11b361e687ea8b1b0f847af458989b61b320e8c58d0b12074236ac3171ef90b5e1f4837a82d3164c0b441d585ca0b5a035c06b03a90e261c4856d09c610aa367cd4714b9169e11d84dd1972169a0c2c22b030917e62fc8b9a8ceb11b433a46cd87de0dea34bc84118f91a3e19b83210fad19fe0c18fb28ceb0e941a34667823a3b621a8c5bd06a2172a332cd0d1499195e1f584a48c770fac2b6461589c6133a309c3a9076235a2301c60317110c862d28c43064230aa307c29d0b05182e1f2838b06f5181e11785bd023a13c2302c0df0225180e6fa8c148bf302946988c4e8bbf16f401d8f1f06ae0e8c2358d611f65172e2de8d3a82ff0c740bf45a38b46325a2d2c31d1fdd163e2c78d87058e19922d1c135026e37d45d945a180fa3a0a2cec389095902a627683f6802f005c054441b802e106a251c01709450ef600b83bc894f005c25342e1802e0b822c9c0171bed01d600b8074834b005c0d24583802e382a032c01700c9075e00b81d681ab005c06a40af802e02ba05fc017017d039600b80e4884f005c2134107802e041a2c0c0171ce9030600b80c08aef005c728456d802e35022b1c0171979158600b8d2489db005c2d144cf802e3a3225bc0170b4912b600b8e5c894b005c66241c3802e070a1bdc01706f502e600b80b8804b005c012449f8036362a196c32d068d12761888d1104b510ae6238222881f0f845c341dd83ba12dc23143b59bda343a1a1c1311d120fac08742158b7a1272087c017014a00dc0878e6902d208546fb43418bd617bc400433f8ac21292184c0171b663a3c2ef4303953a07ac53342fb802e0e0c1f884a285d7005c1c1845106f635ac6968e6a85333f0c61e42259f8631340f781ed1829087e15c833e83ab08b460c412f853e35d2011c2cb0662070480a40219ce6337427640178df20e4c00b8593025e182432b4017802e008c37b80210dfd008e097856300461bfa0d4c22d0545008e00b86f7025e17c436a8708804317e4382401d8a5a14942e44017825e075437d856d043e005c011801d00420ed42078ef503520a6414d82248353008c0108017003a06a40974299825e075437d856d043e164c1998299059e181438285ed0e110a56307867483ab008c00b801d00420a540ea8ef5025e16842c083430682003c2ac85630b950756097829508561bf418481d50b4216041a1834105d615642b183c50e090bae14c806904ba0cca14ac70903aa0a5434b86fe852b164c09785ed0e0a199c20041d5825e008c00b801d00421844305857683531844305863a825f1c1c18182eb002e0074097806f00e6015c77b849f099e184c30a82fb099215a4249855b0b3a0a5438d87490e461cac0ea84ad0352160a2cec2eb002e0074097806f00e6133c2648ef10df5160e1778fe2899f133c382449f85d6005c00e812f00e60c0c38183430976148424f44cf899e0bac09780230042005c00e8ef500de3bdc1e486fc899f0bac00b801d025e0e4c03944c5953629e42de8a8c825f1c1c097852d1a861be2255c3a51871062e0c58cae85f7159400b801d00e601bc262849285af0bec68c82d686df31844908aec85d71c1c2ce81e7068204bc294836f072611541dd82ea867f0bbc14842eb825e184c267870d0e0a04bc30b86130bca0d0c19f85830e4e1cd41e28733018633bc39084ab05de) (q (ReplayFast.packedGroup 6 0x1e412440f381e62b5c0bd82818a5e2c2a0bdca2303da14c4588858b161a11bc35a8fb481e700fc03c80f51faa0d7c25084e501e614c41da8eed1dae0ab440c817b0aa609a61c8837a83ff3a5c187843682df2efc1738bca81ef0fe407b40cb8cda3c2406540f3806a0d7c1da854701e504f666d800082773b1c098816d135a2e4c3a087d107ca0e0c1d840ed805201140f48e14811f04dc3c3404982c21ef2023c31d048a0e0426a822d04d23ba432d86590cba04fc09b813d02761aec33c8cad0d261a54279808f03fe142428585b90b6a174c02486e50dce19cc359869905020d3429a85370772011c07683d907ae0af40b782f686b713541168ce0858b0c7409b81171b3239c2072c1371fb9017e02282c480032c1c183805f15460d6c07280011446108c0158e0d15f50d6e3e980e581ca2a8a138c44f07b50396138800101ca12145708a2315ca2bec162cf871a6d09c629780e5800203945708cbf0c66346c5858d79144505a651187cb051d0396072862d04e2116c75b819d02da05a41c742719d6e06740b68b09027e1114427816902c507362b484c71ab103960078ae5000205b40e6836500820674072839300820b14298842d04e2067411880411bc635641a783d301aa38ca162c19d04620d6c6808f0f06f214c46b9834f0b8a10520e6c00106ca11441c183e51a5a157c4568e47070612b42988dcc80032a8c0008f1300020d8c0e6839d048a0ea45868b09058a18dc32f8d9715e50ea6122816d0a0611442968b11064a113c483872111bd0e760e68ae4800300045514277827e127a000c001039a09dc2948ae516162c2458882c5088a0c942c585d10c6e1a742ff42778fa600060e68d5115ca2c345858afb0a9613546e98ccd00023f5c35c41cd8a5614bc6a8850304ee14c401983b703ee00cc0b6896904621dec6ac854d08ca176c1ce86d3039a0d04588427783ee00cc1f2838304ed0e3e5868afb16222ac41d48b0884ef08c413b405f860e0e3c02f8aa31446144e56b84a585ce2b9202fc05f1545127e09b8ab480bf017c51187d315ae00a4211c0eb07023e4c379805a80bf017c55143a9867a0ea202fc52f0a62017c56b430f861e181202fcae114462c2c5868b1101d600a402f438f860e127c551838f0a4a2b941c7836308463adc56b8b0d04562c2457d84731cc60b12211cef9071f0e3c55143e383d608ac1f180010ff10e3e585862f1aa22b941228ad715f607ac238838f0fd21efc3cc852909f234ac289871916210e3e1c784a50aee0fac5848ab1084614a4588462f9aa217ce5728ad715f616b67a28b0c87c707ac122822b07c5127e2978d510a56092213dc451096109265858ad715f62c34579802d045e3e02123c19d0462362c13d8249048e1bf213dc19d046209ea208cd3701d618ba183c0f717da33a458380f781ee0c1a170c4511b6e0b8425843b1876236da1bbca5114b60084529426b9e3e104467840f799d22a8c07b8371144614bc292845d025a2b941738b0d15ae09ac2428afa86e30d8c22e8371025a00c407a8dd91ef23c6c009837681ef03dc5f68ce9160e03de07b830799b62b1213bcd6b0ef503de67480f7161509ae0158d370c621a142d6872e81ef03dc22e826b15ca2a8c5118987130a07bc173827715ae00ac21f8afa84d704b422e8dd901ea21a418b818f026a0c1c5728aa301ea00c41c082451ce23ba44c38637044e197c13581e703d61b1c6d5849f15ad03de07b8b0a8b5b0f742d640f78be604b422e80f704ba1f542988e1b0e760d943f5858b16211cee298812d08ba18b41d78d730e860e3c20d8dcc8be711742f944238886108a1f1c7f904ce002c39d865a87530e0422183e284eb36dc1d48274840707ac23882028fab336c2958ae48be7261c09685f280bf162c02f44b388e207ac259834a8fa70f941c184a480bf07b4237805f1b4a12d22f9c5f31bb11c86807829d1e3917e65cd81250bf1128e615872118850f8e1f184a28fa30d0c5cb473b8c9a1cea3e7c46d19b11f3633a8b0a8f97152c572467795a625022cbc6770b2d0c0e0ce823706051f26608846f187914362868eba8f8f00fc70147038e0606ba3e2c3a31e85098611382611e2e045429c47c187e20dea387cd9714ed1ab66c78cff094a0c2c708419f8472363c67f8e130e1e067c18582f0894701ec26a86ad1d3109ee7878c59125a09ea1d8c3a90762128a3ddc03d19fe1c3c14981068f7309444474795826e38e472d4791925e2b623bdcde31e3235623afc3af1fbd1d662c68c2a850b047408d8b868397010467f848b0472067414281ca8eab24bc50d45b18b5e16c23a9c54d1bdd1d46052803f1c321ba47dc43a18082122c67f82711bc503be07783a08e9f13b42878cfd1d611b5612186d48b6316c41bd474d9efe0cec3c5474b9e92091436186611b2d1d262de855788e639cc7b6868b06d63cc2220c11d0882155a3a3c1eb08de3cda2abc13f0aae0b120b3c3e102cd064e65581928e8b02d40124743875e2be2390c5b90b7631221cbc397082908d62de82351b61183666e8f628a97352457940c98aea152c06446018c1a3b52211c7211c4d0fb634e8600876f224c0688cd519a238f21b6c3dd0ad907461f683be828b0cf41d2836c8287108c0a28143076e074233ec67d1c251d060158e3482d305a469c437f888a) (ReplayFast.packedGroup 6 0x18cc31a8c250d76197c68d8d29037e018423581c70cce098472a8c608127005461c80eb002a0e0431f8c2b089603ac00a8381023a38ac09081350c06024c2fc41e1811200040f0848500aa1044590874b15ed01560f0804101d60e0404480010c7e112c02b8015009e015455541e1802a144a0e6cd0d1741071e6138d971835060e044811387f204f2069c38301a502fe64589f705f500562958ec70029024e2de811d089600a435786251a8a181c0c18402802b00540448001012602c46ca8afa8127024c00a80b10112000422580eb0082015c02780bf00ab01a47fe819d00aa1bd205fc0150702022400080b101d6112c03f8ab08163013c56240938112000400a8381012603ac2258d9500fe02c405f89951602264c55c803f06ba02941ab835508ea39b43748c61023a38ac0908b1d026a0e0c08985af06f5048671c86c4817f022400080b1002a024c6ca8afb002a00fc0df846b01120004049844b15ae00a435786250d76181c7da852d18c902c6586801501120004049844b15ae00a4357862516162bcc237860680ff04643ca40698eda0e4c3b740158a5602fc090820d016202240008069002a28ac0fc803d0896378c50f846b023a01fa090c0bf041a02c4044800100d2112c00a8a2b145211b433a868b0d1210e46658351143d02c6295852f017e15cc00a4069817e083412e8069009e25d40588a1881e711cc7da40bf8a5e02fa061c2db18c902fe76380150a560d1412440399efe01fa00ac039041a097400a8a2100d2260c058c1f7007a08c40ce82471d9e362c2c1401580720834511803d03ee12841af8077002a030c6ef40398a5e00e203cc383095900e603c80391d8e2bea01cc0391d8e288a057c3831cc9019608c81371f563cd201cc35f007e3c54250803900ca02bc2958dea815f151c23380171bc207d2032c4a106be3c54763852b0ae23f4c01f81dd19f237ac23383f9009e04cc3708f250a0e3bc40588065106a2c2a03cc089000204f47608d3f14f9013e03c804f0112140c0798121014f00f426e82391b1e33fc0ce867d06160e2423c847f0912073412d81c7055e0ac414e81e1015e02fc05380b7073e09a445a412180f205b4044809309ba08ec65c8cd3010a3bfc111852502422b7c6d186c10b4d03ce295807880f72a5c7aa8c4e80f333a458680f300f20b7417083a509aa0cf4027838100f608d41ef843d1b8a3a1c34185bd0dda287a11aca271eaa2ba203cc0f302da022403c804f05c208d426a833d00f60afa170c08902da0c1a16ec0f309aa05b4044833d009e01ec2978307057f2c246e286830f9903ce674816d011203cc57d42ad86c63c6a0a2c38100f613542de8144809f33a4027425f9e9216f44b5424f89ba12b43e0815c809f05b4044804e84070e0c17041ff84561d1a0c9c54505b9043e092810e82d308bc3a440cb9126032a0aec2391fc9054e2a1816882970a7412740ab87e602aa0a1c6190e2d037e2c0815c809f03cc04981ff009e00041018afa809f08d402789811f82097a027c38308ae00cc281819d15f6097c0a583f11d2e050c00b858501be054c012804f0656064a12fc0010706097c5868239095a3f9212fc3a5070201ec12f83e11561097e26a833d0cd234842a841ff81e607fc12f852f15c9097e1b286de83ff03cc04981ff046b07f47ba41ff95ca140c0fb852b0706115c0198231033a25a43bd85310a9a11940a18f24836313b42e141698a76150429e83b3116103567848cd11159015606a8054828311241b4411f87a6037c06640f38126140c24280f3023e3f3c0e5411f81e61214000814115ca2c345848b0b09aa0f7c21e811f09420e8c11a8af282832c342428b0b1faa33d400080f309aa0e0403d8ae51562288c69b81ef07c21cfa08fc16915c903ce1d08001090a0fe41c0807b03622c2c5848b0d15e60f7c21e84d50b7a050408f81ff08be3fb42e48b110ba2162c3ab80f283ff2c340008af30b7a2c241fc8503065214c42e48b110b2a40020a0caf315621cac0a041b187f2115c2988fed0b922c445868b0b08923d420a1c14b07e207fa0a0c1411f561632069c4ff0729024e562807980f2024c069825f028606c456b42039eaa288a0d8c0010a5a402c57d83a5004206c41ef852d1622174457985bb0bfa1ac41fd41b18a4a2c720a1cae500022bec1d28ad716120f7c21e8b0b005a0cf41c0807b03d611c40d8834b0aa212cc101868309ae13642bd849b0a0a1a440a1842481a7024c156825f01a6000415f83a51eaa286c0168ae10692345465f42bf857e2b52069c38308ae034a156c09300f20ab412f42bf85ce2882156c00115ae17cc2948afb074a2c2c01684691621097e03c8ae4812701e4156800115ae024c1878ae504be288c15f8b0c861f3c5425083610a5a11ac1d18ae516222c24586822b0499024e56b8093094a288a17bc5d11135024e281835f1e2a128476b8ae5048a0bdc187843b08be2c444c28b09130e13741c886fb1aaa2ac40218092861f14a469580f510310bde2508ed71e2a0d7c07a8077098e206422f8532857b3f0c3cc42ad80f22b5c2528fd5144505ee1978fb481ef121c1d98d7081e719c437585fa80f3003c07b852b000203cc03c800100f605ec5118b0d15f62c2426a833d1ecd05ee140845709520cec1b2853116223f84224892480f3))))) (q (q (q (ReplayFast.packedGroup 6 0x397c04840278112044c013806500b60914003838100f62a3c6e88ebd024a089c5d880e518c101ee013807b1fe601ec02d844b001a0e94076802700ca091400a804f011e2e3c6e88ebd005a0454630831d08822ed41c180af04260dec1ee8e7a811f04946e8407b804e00dc032800700b6112c00683a501da29340928087002a3184220807b00eb0fc41c180751c91009e013806500b6003422583a501da2ae4047806518c2112c018806500b6091400a804f0a06022418e8441163a264c4ca8093015f1f0c3de8455066d024e052815b04b60abc307408f80ca001c51540658112044c032808f00b60914003838101263af46e88227024a02c411b80ae81633d1400640af971a039460d4093848a024c73886370cbe1c3a049c135026e04fc5258df515150196047800d00b61354003838108960e9403280210e96024c75e8dd1024a08dc5c5409394be3434522408f81120004049805b80aa336c00a800d00aa016c0038a6f1ba23124045c4bf024a2e6a02dc05b00a901d610b837a80b7022402d8113022a001c00a8dd114da0474615405b8112044c0068015095600546158d4f001a005460881691871011e2968c42801b0034023805b011e01d40458cdb18d5022e023805b057600340478075048a001c02783f908962e147888a73148e0c740454075815e02c403a8f11000e2a0a057c0af1d7a13ec78a40af81ee00dc2818089054a02fc1c1858909ba078c14b80af1eb102fe003896681633c4400380b1088229d202dc05b004d02c60038a84811f1494023405b801a011c57d805b1e2a128423b8985130e1ba403c8b09009311045794047801a001c1c080b1008e012453f8dd1022a04940988ba718c231e409b83e108961432024c049008e060c6354049808e02c4006800708961d2c0248ff314e501263a5824514e637440928b9f18320c9c1f185a50a5a3152023c0b1001a091400380471aca029c0248a8f18c2112c18e811d01161992024c0a71aca001c541874b000e29d2023c0b1001a09140038015009e140c0448183017e011c5478dd106be04945d88c61011e0c7424e8048808f02c400680471d7a37441af82270f8e3eb403b804303ce1fe2023c00d016202fc0c18037000e29841f18a8d06ba06fc78f846b0746011c53b40bf848a001c22580bf02423af46e8835f044e1f1c7d68c6100ee010c18e81e704c632fa090c00708962a1c05fc0bf1d7a374478a84a106be089c08a846b07463eb478380430c6232fa05fc74b09aa0e0405f8a5f07c629e205fc03706ba06fc78f848108ea0e8c1d5806512c2258c5228559024a064a058c00d15f6022400080b102a6048425083ab089609140498c61063a11041938993017e2ae2090c00714561d2c50f40b180b6112c00a80b081db04dc79a8e5f1ce102c6049824501120904630831d08820c9c25083ab07663e8c05f8bac81271d2c579405b800e288a006c055001a3c4402d400d80aa00340fb4075811204f2006c055000e00541c0844b00ea29a461a8dd109aa0454092800d172501d603a8093014f3af478a84a106be0704673807680eb0fe400a80931ba23c54250835f024a339c06280b5185601dc03a80a719f233f41028e290536368c17240a7898601da049c44b000e00541c08a6f09aa3ec45218119001b04dc006869f0eb101fe0538383049d017e1c187c080b700540038a6a80ab0054572400780aa016c00380891eaa0c1a02dc04f00aa00545e64055800e00ac1c080eb00b604d43a08d9500be005401380551a7237d4622405581120054003805f1b2a00ac1c080eb00b604dc4e8834502762e52013c0890001001e02a804f004e00540038ac30a06022403f8e2f024a029c0ae83830b1101fe0278027002a001c0b74055809e009c00a8007179634dc31886bb01120c1c5f38f4917a9001e02a800700fe009c1738ce5009e2f02003c093090a01fc69b86310d7618e402a8089004e0c1c02780b10b7e0a3c68680070546059c5c340b197b63d24603409380fe34dc31886bb0112009c183804f05ce2f1c7a48bbc80ff013c00a8027179901560588027870203ac01381cb00aa34dc31a8d2900fe024c717823f038e03ac31f86670241024e02a8d370c6a34a407580ed004e060c60e8667183101fe02a8d370c6e197c0e58027039a01fc0e680551a6e18dc32f82450396009c07583810c7e343404941cd80aa03ac07680271842060c60e874b1831015602a81cb804e0054044800115c634dc31a8d290cce2bc20e3c7090262314c1628ba282431c245cf407f848a359403f4093973e365c5d3407f98f2365c6294055804e03ac00a8381030630c4225807f172630ac08e8e2b02423f64619402781d6024c0138ff500aa10440768ce51849015604980271fea015c00a85030112072c00a8093004e060c61c80eb070218fc2258ff5008a0054615811d1c56048409a860303ea331c3148d290a7214a41904027812602240008055082234dc31986351a3634a43578667004e3c0457b409383c2024c2428cdb038e09142088d370c6e197c0e68c991b2e319a0e6cd3701d618d46948411070218fc33381cc838f071c0fbccdb002a30e20e3c0eb0896015c00a804f038d07d65cc8df51899071e2428d4700d23ff467680bb1a99024e0f0803b01d6060c0498245082234dc07686310c6e) (ReplayFast.packedGroup 6 0x16f46444075827a00dc092808700ea04f401b8125010e023c0138153063a04fc0068001011202ec0ad810f07ba058454f808d1941058600087370b962a64354864b0ccd0576061864482b70004548808d192d054e00681458002318a047c08f0279019e0008a4f00ce2a6209fccdb027902360758445027e023471b817c827b0034024413b800231845dc80671941044e0008c88817711142258c96807304dc09f8bb6801b009c006825d027500360138113001a148401c856302ba16742e485a501d6015c35b876b01760aac6d182e501263192089c00d070a009c12e8089027a158c0ad814508a614842d2816102261f6c1c284530a42107c2e4851f0fc23fb426281530b161f7a0b0c35f0d1d056e1c28337025e05842ea8455200e10d20a2c13d028a009c290815a82cf015436e415d8262080a0adc5a519b6044c6dd4153954201545494145801a0e14013825d1ba2147c09885210b92169419b87e1028a0e543ed844f08961a5c64f8c9d08da1f741819012828b009c12e8521066e16946bd413d804e097401c813b8a420cda01cc13b001a009c29085a5007104ee30a800c8227113c2258a928073158c00bc1330dc21dda006c0391916005c013800d00723174116851f0225005e027801682270c740758fc30c4e0182027c385011500e600680eb004e111409f808d0c6618d468d8d2902fa0c746e1851f18bd005e0068017009e147c01c80151625013e0068057028900e602b804f004d005e006802701d6111409f808d0c6a34a40be831d15e500360068017015e2a140068017015e009c66d8a8314ea1cdc5434017802e009c12e8add048200e40ad851f14c6081c54a81eb0f1d00e6013825d002e090456e800d1aa23c54250857107460eac01c8b1d18ba0e14642844b027a054c4c6898f09be330c1bd4039961a009c0068d510275003600b8113001a00e454240ed8b7a0474064c3a50aad00e600b8113001a009c0448445027e00e45328c6114fe00b41538a4d06862a3c08e8e6e807304fc222801702260034013808914ea1cdc1538a8306862922006c0891ba2147c064811502620494006833b02c603b462e815d089600e439a82f90f15057663a8baf026e1d32076c445027e03b2089c017004e097456e82410226289c0adc25d011204fc3c18ab30f560c7450f4113961a009c089813b18ba2b6c57f8b1308960b6209dcb070e6e2bca089c02704ba090456e8089002a058c0898adb15fe09dc239884920262132089c25d088a04fc425845b0b4a1a02064cc61004e37440988125175a019c64084bf1929005e1c2808b002e009c5118d511e2a12841d183ab1e06044c064813c82272c4c222813f01922eac1538af481930fd40484017870a005c045c237033a351c2b681250621019e09b837e802f005c0458afa802f044c09d8017022a067437f804315f60e947308b08802f044c09d83f90112067401e80a50dfe005c40d8cf30192019c0064113960e0054089808902c609dc07b415384ba0c742de811d106e20ec7518838828b009c12e851f08960fe40068b0b144603ac0f780691ffa33b4769413d88962ac408c8f350d3e15f4584413b956209dc090ce3b15f5013e044816304ba288c5858277009e07bc7fe8ced0f0100361c2800d0729044e22784450a422c7a07bc78701db0e4c3c440e581d6000a061cd450b7a19fc27840bf8c9205da05ec58d0d421cca058c03101f20b4c03740af870a240c03d4093889e36ea048c985130e1b5a032c31d1cfd009e0138cdb00c9022e51187411611013e0758762804f0004013804f0116312c5778ee3097e2e72045c04f1872009c0278ae50122024c0458dd08127112c25f8dd10a3e04540928c2b173216f43e74091804e36540278ae514de365422584bf1486049436782d91855013e0278ec7160d013e013804f1d8200045878027161a147c1d2844b161619d43448ccb1f662bca03fcb0905fa2c42027c04f1d8e000458b8b19144a011479086250d0a33243c8404f9d8e36540008a2d08961d5451582d9143d009e013804f1871009e0278065004e30bc6e880011e2a12841af83ab017a3eb403b804d098e206403f807b188101fe03c84550a1e0cdc19084a3121501ee1c2800d1fd1009e032804f185e30fc03d807f004e29ac0758c2b023a112c71580031a1a2e5a013ca6b008a112c61e8027182101fe1ae8f1f128a0e8c615811d1cc230ea03dc03b0896000403d8a7101d6000c5ce805f07e204947248217010d01ee2908321066e128c6c04027804e30aa032c04f15c9016e2db858b126613b43684021807e0d7401040558b7a16dc061404f8a463b1c024c001161d009e2378cc70c0e1892010c1bf1df60d5200ac3850c7500362908460800f31c4000c00101120c1c0138037196e009c0068001009e01541d280071ba204540928d4f170e0f840248021028a2ef2003c055074a009c0008007002a013c52d83771a8e04540928a55081e051202ac001000e013c52b8bdf0002013c0138dd1024a2e1c1f08115001a12841d1804904be2f5a024c001009e2fca013c04f00022b12006c04f002a2f34000c0270db20224000802700920154225800d074a03b41fc804f0dc20e04122805b156a0e0c00a85030112137403f837b15520f7425c404980aa012401384dd00be2c2202dc13f1e1a)) (q (ReplayFast.packedGroup 6 0x2d1a0fbc001145d07d60008b3483e7000459c41e380022cc20f0c001168507760008b5e83af00045b141cd80022d720e5c001166d071e0008b708383000451a419f80022d520c9c00116e9063e0008b3c8313000451d418380022d9a0bdc00116ed05de0008b3a82df00045c1416b800228f20b4c00116d9059e0008b3e82c700045a9416180022d420aec0011665054e0008b4a829300044ac40b18afe02c415a413f8b920cdc43d413d8036387209bc00116ad037e06f8c3900022a0c7298b7281bf2a0c0a48137028a012c1c3859f027a352c682858100663fcc0ce82530b26262c0f980de827b04f409f815306c626244c58f3282b70d8c01a8f15098601ca0a9c001154904fe000825d02a62d341b18ebd1ba22d8409f852d1a16056c6ce80770fc2062419b413f80020c7c09f415b80022d842968d0b0986367466b87fd08e62da20a9c02f009615841c38d4b06c63af42cf821101c2178c039852d1a160cc429d89df1c4a0b9209ec15300022df409e8c251e8a31da0a9c00102a6090c6a58b7282a700040ad8b73009609746a5825302a631aa0adc4d5199a1b0c330826703d6308a0a4ca830292321a0a9c03506be32c20a4cf11160d05160008b72827f14b45bf413d93fe3aba09dc20f004904de09b82271d7a2c1a09bc227031a289208bc11706f504c62778cdd0691046e0bd844c822f145c089843080f713a412e816d07f2172419b83211b7a01ea071c54f07de044c071843082270fbc2d4837a81cf337c073410f8d3e1ae47da82c105f903de26a8dda81cf11b47bb40e59cd6009a06dc001170103567a4832f0b9502fe7d9832f1e9102f63338d6d0dd902ee0f480291a36193c38140a99e9216f418e80910d7e079c33d828d1a9902467a4831d1a4d023e245803d0f7601440cf408d9142229444c84af0be221ea044c51d18dd01ee6d48c6480eb19dc1b7406583ae287202dc3c1113d012618e85bd03fd000e36687e68003000c67480008007012428e800119d2000a022c46f18a900e61f0811b1ed1001e0d087008007147c5868b0b008a00e40008457000614842c58b070b6e1124003403f8f3e1e941e783c907aa1e6c3ce80db0ec9000e0018d5d00732c3428f8b091616000c291803900b61484572843d007e081c5118b110b160af47f68ebe807f000c01c8521087a0fe41c280d5162216dc2c58ebf007d016e01c80030a463c54250846b07462b94022854b049901162908b10807f03546dc8933091a06c201cc51f00060e1429180010072263c4c68b1b16262ba422e803f144e07bc781852107ce0eec1d7843f1fda081c414403f86be358a01cc003000200e45118b0700060e14291800108ba14845728d73075e04b467b8b110836110c01f8fc3040e1e7a01fc3e7012100e61c2835f1ac62c1a00ac5b7000f1fd430f87f280072bec5868003000e0a2428f8b0a8007000c586851f000e148448f8b0b15ae2c4466481eb0411001e2918ae480072c34511800101ea0ab40008089033a00cc00181490a422c2c5838ab10e5611b41d28df107c20cb2001c0f509c6117409680151bb2063c267835302d50006001800117ea1474003805a801b01d4781400780062fcc00680071e0607c403a8039000600fc0228bed179a2f042378dd70456189435d806480eb138c11b8d911a8e041421540679d7e24ca02dc00300cd00e60018a570a3a00fc00684a11e2a3c0c1ee84e30746148c1af8035070a000c003807b0a3e374475e8fe919ce107c03c8521084e04542aa81dd044e01dc776851b03ce090c01c807517f500e621d805b0072100c16886a7181a197c3bf826480eb2ff45ec8c011b36388a033c51f17e101962908bf31be62fda02dc16700aa303201ccbd11a562f4c02d8c42801b000c5ef851d00ca001c0f88067009e00340018039008a1c1c5e0406783e20e1401f8003179e29645fe805d01162f0a032c3850006001c28f8dd10ada04546a783dd078200fc0018065074a1c341a3868919960ff42248521181a366c6324065807e000c5f6403f99b6001a01cc00314ad009e1f5837a801b000c5e64007958a000e001803f001a32dc0324003804e01d40478039000e3b1c046800100ce2a0463d80eb0896000a033c067097e04dc0008a9118d203ac7568117063a02fa047c00d1e22001a033c001173a12fc625400780ea009c0038039801a1f4c01c4007800e000455d84bf163100e60138075001a023c7638f11007238b409880671b2a044a01cc00100722ea461b8c8306fe315a047c00d00ea009c00080390112058c0478001007210ec07b408f8a522c9c2278788811b00045d98ba91b2a293a043c0a906f501d600682bb00c9019e0008a8880cb0124013c51d001b0004013800d027a04fc03a814500ca019c043844b011a2ee40728a9e811b04742258001045a02f45278d950cce05745d440878706107c18e800115222ecc5008a030b4603ac08b81770c8e346c6e18ead095a326c0108c7a80cf0c74000813b0176019c0ad80bd011a2eda032c027001a04f409f8075028a000404381131926112c1c18ebd044e374408a825d00ca039c05e808f1e2a0d7c7f4807708aa1032047c001175203b45c840658896000403283a3074a12846384087801a009c09f8075028a0c74000808902c600e409d80bb0f121e1423086110f1a) (q (ReplayFast.packedGroup 6 0x2c000400d8172030420b400b99b608da000c145046e33a4000800d00260084011804d001607cc2258d790c4a351435d86db0399013601180010026008411b8ce91d8e01340fa828f03950136667868d04023b1c0ee8d791855008e000800d0026008411b8ce91d8e098412d819904c5004e006823719d23b8c009825b04c6078c3218d4f02c1004e11b8d4f046e3af41138dd1022a3b8c0068001095233a414480230b7a13cc00986bd07c21a1c33a8244804707340e581f90c86091a009c4f30d7a1afc3438ccb0cea0ffc22581f2801b00042548237006e33a47638023001a374475e80a706be12847d683b51dc604541138eb300260eac026807706b2066c40c829b0ea6175c1c280af0ada107c1ee805505a100360118001046e33a4763802101b60e1400681f5039606a4045815d08de0a747b1400d809e0084075844b01b6000401182371d8e30ac061862500c207b4006823081870e146a2836d0b95013e06d80230a4201ea011c001046e33a4763826104b6008c01081ef1aee18a4694866718c1008e11b8ce904b63b1c1308001095200dc75e835f09423c547d68c611d660eac026831d00ee0d64011890512120f3440b40018002099a002c1e90325000611b8ce9000a00040b3851f03c1000611b8ec7026e0004027822b018605a407681d6818708dc115851f000a071c0768248800308dc00280010a3e0932000c04f046e33a4763823902ce08ac2258163047604640eb80c30c8a199c0d180010429058e7d88236809f08dc002816302de013c6124163800a147c06d8ff302c5036e06d8236837f16c468440db99d21b6412680050042318412d8ec7006e09840f8826301d6199c32286470c9a346c6e180db090a06fc0b0846b005207a40c28f0483e3093400286d904b60084763826103ab02f4630410d8b3e12dc653409f814a026404e810d00220144143830b1f72027a0e8c2a51e1907061ae8aa68367095c110838704b202740a38ca305be147c270410b861a042c0b241af9de63a6a0d5c3871966006c125809d1e7a04fa0d3c75f033f0e4c316416b8a6213d20a9c4db027d05261c381c5196500860108a22827f0e1c1bd4021827e188c0108a6a827f008412781f102a5008636c8ce9027e295c66d8ee31492008422583e10292353c5328a5f01aa299a0a4c13f1a9e3fac0fb413f99b6008409f86d9150d04fe53a813f0db205ac53d825d03463fac67885bd070e08ac6748a57089605240cf835d040e1d3c44c82eb01aa3b8c1f08a48833f112c1c981498b7a04740a4416b845633a40768a56827f08242de8ce914ae082418e81530db2068c12e851f02d6081c0f58521027d00861118feb004106660f781939ea61bb20c7c1ed03de2eea0c4c1ed03de30420c1c6d9046d03be0778ce9046d05462ae839681df10cc007815108b20e2c6da8e0901de06cc18981d1086903be22c81510b0a2d241c580ee82ef21d444f81d510d905c67e186f882a7054c002826882bf15c401d852d0a4a1214007846102be0de4146415f86f60a5c1f78ddc82a71b6413b41498bbe0dac1684125888602ea074c3871ac502ee2e880ba80b317740af805881771fdc1c987ee800311ac78a800081530c4c18440919d16178402cc3130139012638d81a70e09008606f8a9080173b1c0cf400582a605dc05481a3030608ac05d8005005207a404880211caa1af468d864f035e002c76f402188d611cc66b81cc800b04940a481ff000a05dc05481830456054c26a82090cde062403c802101da0702002c1770152060c0a98125000a05ac0248208800b13a405481a302ee060c05d80e900b20012074c46b19ae0a2202cc1e9005208ac0b88e54800b060c0bb80a90456054c0f480910052097409281a3040e02ec26a84e9031e3c7c66b83a308d6395435c86bd0d7e1b0c3498d1b0c9e332c33081ab000a06bc136800b03320c8c18c805902ea03a420183fd05220d9c33185090c41063e144833b0f41060e7638136815304940548183031e05dc0a98193041a067c61581dd823a112c13e419381523b1c118418f8152353c69f82308307093c10681f6815305dc0a98125030608240fb822d023a02a20c1c1dd02a605dc08e822d015202447e1817b8a5a01ea0bbcce902ed05e61b98cce82a7336c0a24125824a054c1af8cd708d63c7c1d18dd1022a3af41138e550d7e332c67481790395049602b8cdb01be374408a8ce9024a3b1c0c183a502f6072c5c381f507c2097a0bdc44b074a05ec72c86a7087207747a4813682f708fc05f824682a7015c0a9835f19ae11ac78f83a31ba2045475e82270a0613a47638e550d7e332c7038eb300ee064c1af8cd70986034a0bcc3070b7a100c6f4843b1d56063a0a9ccdb01bd02ee0bd82a706be08d40a9822b08de02ec0bc417b82f60d74153c1831e8a054a0aecce902b90a9635286748547120c6be40f399ba03ca14ec0bb0d790a3e236860d199d0a361bd8d6b09ce3f4c24b84c10ddd0006000873c8513000445b4277800228fa134c0011481099e0008b7884c700045b7426180022d6a12dc0011681093e0008a30849b00045bd424980022d92123c001165509160008b2c847f0004594423b80022cba11cc00116b108de0008aa2846b000451b423180022d12111c001147108260008a3283ff00044ad41f98002) (ReplayFast.packedGroup 6 0x33c46f58cf9015e02747d883f704ae034a057c4290206154a01ac00100960d7c01a807302b602ba033c067126d000e000801501de0e1c0d6800702421e640a484c719da000c3b64121800200540778387035a001c1a781210292131c6768f9882431e743cd83c3078e0f143cf87650f4a117c4494117802a3102086c015187103de2db8f3b0ba21d72071c4631da20002062c3c7112102566d78000811f00041d683a7070e03141de4017802a0cdc2d280168093005461e4007822e001a020c01513a5001e00a800713a600540008e9b06ba3c5400387290afe002c0f28021008207bc3d1404180023a6c1ae89f3000f000474d835d00160e1c0078f15000e1b64294808d0082023c00080150a52079401082071f860124648879f0f521e8c2b488270dc6164430f87930f2e0adc2ad87a7043e0bbc17f4049802a00040108fc3040e14a40f28b0b0f3e1ea43d185f10bd2209c30f887a8083000400a8e9b06ba01040248c3c811b000439680e300b1012600a8001070e001c2948c431d360d740058f15040e03dc04a84fd021a038c02c858b1ae20ecc7f6808d11460122086c001002a3c5400583871d360d7429480f7040e310c3968015188230ec22182f681ef00540c48020812b000400a8e9b06ba3c5410380070a52002c0f284dd0a02187c3d14007800e334c586801500023c5474d835d0082001c6698095040e03dc0868ad708de08ac42a410d984a08ac3c740f7802a001c6698ae4812b00540108189002a0a640104007800200546b88e9b06ba002c1c381e5034201040078f1500420904678814b000e3f0c37b80c50e9e02540b88c50818b000407b840b027d025600a80211f86304c04a85bd0f922522003c015008209046748001002a3a6c1c3835d001635c4020824119e2045409083a31e2a081c29985e50042001c2d884ed09ce04fc1ee83e90b56339c062810d1f2a03ac00a8bd717da2fd412f8bcc800f000474d800f06ba002c0f28006821b0434409880905d2201a0a5c001070e052a090c0011a2636d476b410d902a204440788090842165c180410987a20f2c4444095802a0084112843d182501d600a807480a300041c3810c8083000404a88ad0082002c74d835d070e07940078d6f033a06841498001016e048401280511b5d02560008387012a042400d800b1d360d7445681e5001e068409041518b622202090c3ab076606fc3744095802a000478a8e9b06ba0dd4154814905e204244988019001622b410581e5001e02541098d4f034220b409f812108160ecc38841218002005478a8e9b06ba052415483750241042600a80011e2a3a6c1ae814904160b2c1ba82a905e222b4020800b070e07940078099194e06740d081cf004a084c05a813f03220424145814b81c61ba20a4c00100a607646534147802a1c945854077901a01dc408414180020c54054809c824300541038ced05e224f208bc3931c2d03860008515194d03066d080008117005404540af8002005447880350096038478a84a1056201c465881b90181013e203818107a500560008623002a02bc5864015809e03bc7638b09028e14c408b858b00163b1c587804f0a62045c077800b0a5e3b1c09085950282117421d84d506fa174400a8b070b6e17ec37585a10eba187c3ad41479d8e0a020a0cb0908861fdc2e88b0e824b2b5c1178af280cf019c2f7890a824300041c387b880fb2ac45628121160d005600a8ab0809f000476380151ca600842978523029605440928afb067a013c26a837d0ba205243418ccf15922adc223807d0a4d013e000833d1ca600845918ccf0d06013c0a44125800205442978523029605042988387028e1cb47638e53024a2c3c01085d1158a110c2c580eb033e20ca0a8c531022d052e76381471611052600a8ab10c362c3a092cb1b164604945924147828205ac00081411d6e14bc0a441419d8e2c1c763852f1616000476381410a4600547298ab1161e16dc01084d501ce2b1457d85790d4e1a8c21c869501d613ac3e28270828314c45884137853e3912094c5e10b520b5a07bc3ad0e61030e3b0876f02e61daa027c4d303550056298852301ee14bc061804f0b2a02bc08b8129054214ec2a2857f0b8604dc230801508860cd41b4401588c2281c5f7801513f904de0008387028e0274139857f068104a6000838701da052c00780c3056a013c08b80f70a5e16540578e53049632cc04e80190022006c0a38ea108c2172432a81370252040410e827906d205040a2c44f08862fe209bc001070e32cc00d824b194a400c26841298002003c1c383651ad61d4208cc5bb0b6e318200ac58b089e005464541178002188c58840f781ee04a458840f7834e000409180c3009e165405780f71926322c61680ba81ef14bc0948b0b022e00042c58443070e009c26981290246046457d80010ba2394c0108f7108da333c113868b0d92187434e80f7096a1b542ff41198002394c0108acd160603ac2368ccf0d161a2421c869b09d609c42d98d92822f04a40278b0881db000402881550131036e00083f502a5030e000838704a2055c04e40af83a60002053c48b08fa081a045c18f0e1501de1e1880e80c33c2c00040559b6a0efa027c00107162082026ccdb004703bc5624013800236d4228838b07ca14b408b8151077d002e7f580018306)))) (q (q (ReplayFast.packedGroup 6 0x2c0848ce9008e007421d8047021233a4005801d1dc6017c02a8455021a0f7c1f0818e80ab042401b8083008e33a4005801d00be0f7409f821703ca018c0b0846109ee016402a81e10a4a0e4c105806680b3044c02c401d80c6069c296801d099207840b0808d0e25017e08486b7022a011c01d802b1d22043202ac0d105c900d601a805e808f336c084403f807a04b420d8af9043a171201dc00302ad00d60a38065038e086c04e401589ba04fa002c003002a001402580310ac200d44c38afb160e00ec5858e05074a1a2434d81cb1f362c3c5888f450a522c3201ac0310096158403181dd0356067c6e88ce90106025c1078213004a02e42c9813f016a02cc7ab80b10852047a002c0150006008401a8ce91dc600145f68bdf17ae2e1c36c8f6b17e5001601a86d9000900a60f881e2800b00840f480150346000c014800502a60cec3d0803f08de3dfc636403f98de11c4647402983d231ac62d8c8708e60c740144005804205ec001800518dd00d6010801500062bec5838035000a2b1201ac015160e000c57d8021006a14a458883a50dda1a2434d8f9b0a4a2c2a01acb0d00062bec7a281b3161d00560d1800319b62bec01a8ac501d200541b2851f0a4a16b458740358006336c57d8985130e018c01a803b004207a402e8d77161a18a432b8d29156215dc5848eb915e500ee1b181cc806b000c66d8b0b03d605b40d18063006a2c3432b8ab10076054c1b2880b0aee2c247ff8139108900ee031804b03ba14a4588858b064a113c0d78069031635ea01ac00315f63d1402e8b0f040a008200ac1bf08ba0dc40a482091bb1001e3ed87d9079e1f7a001c03f1a9e00d4010804700060154024803f00c606b40038cd3036200ec00a834f01890156001810900aa001c023800b0db2034c1a781d91a9e1ce41df8393000e00d40238cd30362008400a807680ab000c04f403f80060422014c22b005209b2001c055008e00d4010803f1f86054c001802102da2bcc075831d0eca1e5c15581e280ab011c01a803f02a600847e180070db200ec1a7806300a9023e0b681ff02c21e5a01dc03b008e02bc1aa403f806a008408e81ef0006011c0b6800708d603ac6e1862b0c3a023c22584b500d2161c7fe819903123acc1c9803e8313047401a8021000603ac6e1808f0c5234a43338af2811f353c583800709162c340018035004203ac08e8dc30c56187431286bb03de001c23584b50b160624003848b08f612342358987130a023c6e384150b660834279418988b62c4208ecd4f008e0624003848b000600d4010846b16422c5457b844b045a04742de866709e219120c4c04719b62c2a04fc0470091000604f8000812302440004015802a062202cc059000106be0d78000827f04fc00040e981d2000209ec13d000106ce00080150365087e3058000843b005415141ad835a000210acfd10001034e00a80d2841b00543e5420b802a128a0cdc0150335082600a8e28840f0a2c00042059a4600020ffc015064104be00a812e831700540c541f9802a194a0fbc015045107d600a856683e7005425e41f1860a00020f6c5cd0001025e04b8000837700540dd41e5802a30aa0f1c0151aad078600a8c428247048c00040d981b200020eec59f0001041e083800083b336d400041d79f1a00020e9ce4d00010736799800083970e3400041c79f6e00020e2c283000107066e48000837f36b400041b9838a00020d8c0151b7d06ae6a58000835321bc00041a79d3600020cfcd050001066600a8cec8137026c0004193802a14ca0c7c015172d014e0298000830700545764173802a30fa0b8c01517a505be00a897a82d700544ec4169802a2f3a0b3c2530001058e12b800082c3005419b415f802a0ce20aec0150665056e00a824082b309540004157802a30ba0aac0150409012e025800082a70054103414f802a2b420a6c0151775027604e800081330264000414b994e00020a3c159000104860a680008237053c000410f802a2ba2084c01515c903de00a8abe81c70054575406587160002031c3870001011e01a8021008e018c0f4835d0466001a031c065090a2b5a014c0290cb619743268f38808f0054023806500c6147c053c01515dd018e032835d00c618b4045c01515cd018e00a800100060194003847d08d62bb47da86bf199615e455581c10746046c17e811500c62ba2032c015000605b41ae852d066e00d401083211d6603ac3b54003811633a4000808b01de001c1c380031d36117c0a080650a3e09640714065802a00040328387011603bc0018e9b08be050400380e9006a008429984850902130c0d880f7014e2c3207bc0151aa62b92053cb0f16122c1c58885b7021e1c7407b4065802a00041c3808b01de000c74d845f0282001c695803509d2029c23e84f900ca220c44388850bce2c42032c015004201942458f4f15d9000e01a802106ba051c045835d006a000a045c00101160d7474d843b070e14b4003847d090a11ac5628f1f04d611840308b8702be26ec4d889b7042a26d2045cac51a9e000400a8121000e0d3c01a80210116081c1c38ac50db2015639c8055018b0e4c03bc8290aca124c03b8109018a222a02ac00100aa06b2090c12100762b12090c1211a9e2b12090c355158a02be00a80011d36001c2b883871fa604fc20283990db2) (q (ReplayFast.packedGroup 6 0x1024209860101110256057802880cf00a402580630132117402680d500ce3bc40c0841c80cf00a4074845d0b32340a026c029016203a2014c04b00ca047466d8063001e043402981a7013202c4014804d013e087c1f2806703a6084c09580ab00ea1ebc04a8766815704ac104810e813f0134025806301320484091409582ea1eaa026c04b00c6077404c811d009a04847cf404d8096018c04c8053001e0f9403380e103a500a6032811d0096072c0d380b10326018c0ee8099001e000c66d8975012a01340d68029040e3e7c06e80ab01ca0f0404f40e580661bc2055c04b0676070c019806e813f018c0078065032625d404f80299ab6009c0558028813f3e7c04f8943127e0f1c417409f813e20941e5893a813f0f441e1882a812b336c4ba800f012a184c10f40958062047402581a7013e000c0328063001e043402980950d56068405881dd0132039410c80271f3e04dc7ae806e81cb00940d2839b016a039409b4095809600cc0ce80948247048c103411d821a1144031811d025104ae01980d28253012c03181dd0132081c7cf8123826e0acc06e810d001e018c02580f90062041c058819b00dd04860868063023b009c10d8e4a812b00dc01240658006149403286cb00c63adc0d687e70a52069c04a84dd002a009c20284070fca047414f8207003200447dc411d8dc60f143f54095812a0196031810d02ce019422e85250d5a02bc018812d00de08240ca406580961f4c03280630a4a014c04c81dd0d5a04dc7cf8155021f00c403740f583ea031206ac6090c3d02ee0f8815e816f003c03181dd04fe0262024c1f1009101b6001804108ba03a4091804b0162018c04c812100da02ec0578031025a3e740ca859900de0524104800f03ba0b2c0e289f30a8e14ec24781e7062e043412180ef116a0e8c0e5819d004a02dc0e78227132a11b41a3868b0872197c7b7826502d502ee0178d2e80db048c086804108ba02ec29480e900da04b413781948177048c01880af00dd025629280d480ff000c365404780c6011c290830880830104091851d00fe037c644407f81de010429480630282147409580ef1622112458780bb161101066748b0d023a04a400e8041012a01fc38a81e4812b03bc674810e8083018c094801d00960264090810d001e03d40208094825305b400780630252353c01f804b021a03d404c8121130e0252094c11d02da04a409c8ce9007e01fe08e8ce9009607b4395811d03a23094058807e827333a408e8129074a39cc3448ccb1e1a04e43954129874a03bc0078063025211cc1158e730d1610e46f98c8d08be048c025810d006202bc03f806f0162079c0a4815504123d2c0d682a105a606440cb874507a5048e0b68122827305b40d481ed007e012a094c0ef19d22b6a08ec16d023a048e674803e823b043406f8163191101fe01880af004100fe562801d004601fc281803f0006047429480470d962c247658b10823b00740118ac5007e2c2c00e8023158a01fc586820d1ee1046e0ac811b013901fe03f8b07007e035203fcb0f0dda0e94344851d19962c34290807e807f2c2401f86ed0d12332c1d281230a5a01fa01fc02b067a018c08e812309d204a47a284d50c361a0c1a483a3160e2b5c074845d0a5a133401f41298a3e2c3a091c5251619047658381231561045e224849080a7014c0b3814a81eb00cc07a41138a3204a207ac0f501a504266308bfd17ce2e1c60681190071038e0158e9081af0384069c0d300dd035600186cb01d1014602580e100a1032e16a80fc817f2ff47a28bc2817b0a7c06e80d70b2601bc0da819a811304fc00a8511032501960318656805317046b4400d806a03bc00680650052012c04c813500fb000c03e4079821a01e47004029800603bc00686e1019603ac0148b07017e007405e8b0315e22abc0bf86451a8a16340444029801a032c07580ef02661b84225808b00522bd2065c00301de2b1c5608b87158600e42dd85f5159e14a4565400d801a004e75b80030c2a1b2c2928012801b0f94032804b021a11440ec81dd00ce00c406580e1001a007c25b40cb821a087c00783e508a2019c025806503ba02640ec803100de052417881d3043209d41698025016a047a014c31d0051031616680fc805303bc032876100521dda05ec0bd1cfa0f8455640bf889603bc3708133017e03143be8455002d031607780f7030614a429281e103fe058406580e30b1620fa05fc0ef0dc2042400180ef017e2b045c38ac307c20e9412f40bf80062bcc22580d5017e0f841d28aae80e700cc06280b100e50436031804b013503ee02580310276026a07cc04b0062026404d807180e6061c010405780ae054a010c071004101ce039802080df01bc01040f581f60082078c0f10041038607c802081a707ec010406d80da0082062c1fd004102c61b18020815f03d4010402f805e0082018c031004100ce01980208097012c010401782da005a027c40b009d028e0bc801c806f029401b405980b21cb204fc4bb01c1025e02f8d7681230a3c00e408d86b60072035c06b007501de0ed803a80e3012c0384073809601ca037c04b00dd019e0328d2c80bf07bc00e40558006279a024c2cb02bd011e031809109ce16ac09f40378032028c103401d803a002c08480370106089c01d8049022e3dc436c8172803b) (ReplayFast.packedGroup 6 0x14fc001856b004e2f9402f8ac51a9e015c1e0889d112a0f3c446402981223d846128d4f007d009e00484990b6600e401f8b871a9e163a00bcbd70026005a00dc0310096035c08340178012012c00b80df03962ffa00bcbf30096018c04c813500062b140178d4f0106020400a80fb022a2e1c05080ad07c203fc0108641016210e41e08f62802b012c0318099021a00bc04180810426040c1bd40138db22b12000c013044e063400980010036089c2f2803509ba00a42808525002a007402b8fc3005a1c7a00ac009002e006c01a80010026089c26e85010006005429284950bca00a4013806300960264695842900661c4a01ac013003601d2019c0bb00920b3408740178026006c03a80130036009c03185e50a4a00cc00b80988067012c00e80571f86023c56240178002004c11384dd0a4a140401a85e50052005403180ed0036009c001810b0ca215940b08016805b179466840278012000c02081f70012000c020803b0db201ac0c28c20803700cc0168013044e003c03180530236006c2bf8027038a0b4c0e4401b8bca00a4000801b068100ce0168013044e000403185e5006600a41a080bb00921c9a019c02d0026089c2f284cb1f1500b600085e50052006c39140278afe0b240e2401b80c617940f8803d00360b2c0ae401b8012018c0f885e50026089c029800f1ab20b0c05d804100a9005e1a080018026089c00d80270002338c5624001801e004c1138053003606746718063000200740b7804b021a00cc04c80d70349000600483250026089c00d8ce3004e179400b81610b92363c00a8001020a1dda00bc0090026089c2f2801b19c6005a000c009022a018c6c7801501b637ec2e3897f0001006e0098227031a00240098227003616cc0228047014e053c045802d074a013c0c180f31ce5013e00a83dd022d011e00480450026089c00d80270b661794023801507ba013c0168117158e2c6422780df0112021407a8068809f002455e8ad9089e0c941d283fb0a4a1a9c1f68c24808f01d400940458026000c0fb40278bca004c0228009008203bc113800300c607dc2768d070da224c40f68026808b03bc0d480268053018c0234013802600246748023808200660018afa8027002400985e500ca006468580290bca0114011806103b201641a080cb068200741c98dc1009d0166031804b00ee0262027c3930012179469584cb003a000c3f6804f0a4a042408c85b917b1013e2f280d11e121fbc75485eb1f8621c2011c5e5004500a600480630bca11840a0802380de019a00cc00900ca004c2f2801908c200a4037804f00461f6a027c0090bca118402780590e2501be0048d0a8053112400481448047000c2f281f903fe00fa00cc5e5042a008c02c8079003200a40ad8073032500a6031804b013217940148015085201bc38940238012179400e80170045021600e832501250166018800f00c615fc02c80b101f101de2148095021901be2f284fd032602c40d3404f809e0432033c0670fc61f842f487da80cf019c40285f70fed019e2f585f10fe901962f2816080b31b8c16a82d300dd013e03185e50151009e00480630b9219ac26e80868027013c3db80130f5617c401387ae8027013c3db801300c6179405d82cf0f5a1ecc2f683930f5d013e03185e5008f0504022c06300b217642538519085e0272014c0630a3a0162009c0630bca03bc00981410f6d004e004804101de000c2e780270f5e004c2248c750a3e174463d402787261eb200dc0c10036072a00cc13d0395004e3d787b70bda17c42f487b30f5610043da4011808a3062004c0850052004408a804f19b600340938b09156234cc32286470c7a346c0048e428023019c014807700c6004c01b80d901fa0b1c150800f0032009c72586130436033c008809a8033019c014807700c6004c01b801901b203f4150800f040e004400d8fb90622184c09f401980ee00a4033806301b203f416a82c70536336c062806502b6004c00c803d1f3e00dc023809d1f72084c108837b081210140a1407780ee00a40758084812b084c09f408599b6019c562401980c60fac01382170426044400c809a80ef01dc113800300c6019c0148065010a02542d984ed013e1da40de856f0eca171402f845b0a5a14843048be5180e1dbc604877100560f3c098409f812a1d8403b8067013e0bb414a876a813f0214032809f0406319462e844300d1027e0018067005201942968c6117aa028c5ed40958ec2000c014877304f602543b482f5013e116c29686cb034d027e031806702821dd4055859b07f20ae42f5833e812b09ec3b9876100c6019c04f809505e602ae0b0876a813f09ec001806300ce116c2968521034e10640dc856907d2077404c8e8b03e6186204ac14101a21dd44a98770810b019c04f80770006018c033845b0a5a069c06181b9052a07c404c841909620fac097816480ef00a4001806700ca021404a876700ee00fc006809f08b61dbc22281bb18b9027e0b081ff0ed502560148067010a02260758ac480cf01b4027c00319b62bea026c51f0d9500a6018802901de012c026806308ba043404c81dd1cae044c0338095013e02ac0ca8619009e0222055c029012a01bc0a4806d0096018c0ee85610596015602a81c4813f025401480ef009a012c03180991cae117403383d3021a))) (q (ReplayFast.packedGroup 5 0x1fc00e8d4f1f86015c00640118a5a000c376868d040201b400e800500ba004404b8ac51a9e2f02008cb0b1a9e3092001c029003a00146a7800300ba008a002c0110db2006c00280eb0896006437686890d1a34a410080331e4204d4021801e80371b6401f85290035003e0078070806f018c07d400b80c600da003c00b000d0026004807c8073018c076403580c6081a009c06303b9000600080128067002c0be402d80022fda015c0011621000e004800318d500a60048b0680470024611401f80c6026200dc00300022c1200bc00113350016004801700da00745838bed19ca03ac0028c22802f000c00486d915f900460018c6f0012321c00881d5003900460368bf2801b002c0d3861710e1002e005816d00c6005c008804b00620264296800d1dc61adc0418d4f017a014c07d8023040d0036005816d0022006c18e80630062012c0b7801f004a003401b401f803e00440188027021e00ac01480c680570024008801f004e043c08681df001605b400b801b0a52018c025809903ba00c400780030266040407681c105e2034c066815b047a143c17140298aea06da013c03101e2014200dc0170a52018c0058011009605b400b852d004e006c0068031006e00940ce800318c2049419d8dcf0f61006e0048031021a012c007800300c605b407d815b014a035c029801b02661b8405b857f0a921de2013c03100c61adc0418d4f01f6014c01b8023816602d40568455021e0554169811e8023005c005816d003a0c74001852d0a523ea40088d4f00062bc404480a315ed005e0ff800a8023318400e805706763f0c3d08f7f0021004e0018c728017002c67480090046002e000800b03c214a407b800903ca05a40b885bd003a00ec0178d4f010602040a68227022a0322005c01717ae009c0058013158a1b646a78029005a00cc004800100563e2460040338002303c22a8c04805b00046068455180500ae7a48dff0d7900a621d80090052302c5ff8715179100a600480bf07be00a2009c0090002002c013843b00062f5c5f08beb17d211545f183df158a004c5f385bd1e921afc6658ee3050a0ffa014c02b01c60bcc24840278006005c013804d034d009e00b802717ae00240008c0f00062fac60086ed0d1610e40d38f49181a14943654027862e2f5c18d80170012000c5eb85290a4214b4013802917fa2f845ff808d17f500a60008bd70006018c0168029180e017c01f8d4f034e015c19d83c1037205dc04c81510d6d00b60018be717ca16f402f8ac51a9e015c19d805a804f14b429085290006018c2d98609005a13b4013402d80122ff45f08bff01ce2fea013c0090932) (q (ReplayFast.packedGroup 3 0x2040418d4f041e00dc029852d017202d4087820902aa0b4c00340098006004c00581d701de0022005c00d00162c22006c00500020034001802f0106083c67480150b2600d2005c01900060014000801300360044014806d0062002c01281df001e02c44c38027021e00245858b0d007207441788e9e801f0014000800d130e003a00dc529002f000400d801d006200140068001002e003a00ec001005e02040418021015a00da00dc02b0002001405881630db2064a009c135001900460018012801b000c00f400580020432001c04b00030004006801d000601ec0024001801a0004006806d0059003600880190a5a) (ReplayFast.packedGroup 0 0x1400b80030002002c22a8009005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20508 : (runProg 6 (evenMask 217) (s20508,get4 s20508 0) p20508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h35 h36 h38 h44 h72 h74 h85 h94 h99 h102 h104 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4901 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1034,Z6666,Z1034,Z1034⟩,⟨(R Z2354 u38 38),Z7478,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3290 u56 56)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z5377 u36 36),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6846,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2581,Z7760,Z2581,Z2581⟩,Z3620⟩,⟨⟨Z647,Z5691,Z647,Z647⟩,⟨(R u27 Z1566 27),(R Z6998 u6 6),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2804 u102 102),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z804,(R Z6062 u6 6),Z804,Z804⟩,⟨(R u37 Z1974 37),Z7167,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5021,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6721 u6 6),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2388,Z7528,Z2388,Z2388⟩,Z3341⟩,⟨⟨Z406,Z5415,Z406,Z406⟩,⟨(R u91 Z1382 91),Z6882,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2642,Z7846,Z2642,Z2642⟩,Z3743⟩,⟨⟨Z699,(R Z5765 u36 36),Z699,Z699⟩,⟨Z1622,(R Z7031 u6 6),Z1622,Z1622⟩,(R u120 (R u104 Z2893 104) 120),(R Z4432 u36 36)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6130,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z2112,(R Z7349 u94 94),Z2112,Z2112⟩,(R u121 Z3132 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5152 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1147 u94 94),Z6746,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2439,(R (R Z7658 u35 35) u99 99),Z2439,Z2439⟩,Z3447⟩,⟨⟨(R u74 Z500 74),Z5491,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1403 27),(R (R Z6935 u6 6) u94 94),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u120 Z2685 120),Z3816⟩,⟨⟨Z739,Z5799,Z739,Z739⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7079,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2933 121),Z4592⟩,⟨⟨Z922,(R Z6358 u94 94),Z922,Z922⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R Z7402 u35 35) u99 99),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,Z3196,(R (R Z4818 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5337,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1212,Z6800,Z1212,Z1212⟩,⟨(R Z2484 u108 108),(R (R (R Z7702 u35 35) u94 94) u99 99),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3551⟩,⟨⟨(R u91 Z555 91),(R Z5545 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1501,(R (R Z6971 u6 6) u94 94),Z1501,Z1501⟩,(R u101 Z2740 101),Z3880⟩,⟨⟨Z771,(R Z5986 u94 94),Z771,Z771⟩,⟨Z1860,(R Z7122 u94 94),Z1860,Z1860⟩,(R u57 Z2953 57),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R Z6518 u94 94),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z2285 37),Z7447,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3262,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4940,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1039,Z6682,Z1039,Z1039⟩,⟨Z2361,Z7484,Z2361,Z2361⟩,(R u120 Z3301 120)⟩,⟨⟨Z300,Z5382,Z300,Z300⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6854 u35 35) u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2585,(R (R Z7785 u35 35) u99 99),Z2585,Z2585⟩,Z3637⟩,⟨⟨Z657,(R Z5714 u36 36),Z657,Z657⟩,⟨(R u91 Z1586 91),(R (R (R Z7004 u6 6) u35 35) u99 99),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2827 u56 56),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z815,(R Z6078 u6 6),Z815,Z815⟩,⟨(R u101 Z1998 101),Z7308,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u44 Z3066 44),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5029,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1106,(R Z6727 u6 6),Z1106,Z1106⟩,⟨Z2412,(R Z7633 u94 94),Z2412,Z2412⟩,Z3355⟩,⟨⟨(R u65 Z443 65),Z5425,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),(R Z6918 u6 6),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2647,Z3749⟩,⟨⟨Z706,(R Z5772 u36 36),Z706,Z706⟩,⟨Z1640,Z7056,Z1640,Z1640⟩,(R u120 (R u104 Z2899 104) 120),Z4520⟩,⟨⟨Z898,Z6162,Z898,Z898⟩,⟨(R u74 Z2150 74),Z7360,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z3142 121),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5212 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1176 85),(R (R Z6770 u35 35) u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2447 44),Z7675,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3472⟩,⟨⟨(R u74 Z507 74),Z5498,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1424 91),(R Z6942 u6 6),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u120 Z2690 120),Z3824⟩,⟨⟨Z753,Z5841,Z753,Z753⟩,⟨(R (R Z1734 u36 36) u38 38),Z7085,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2937 121),Z4652⟩,⟨⟨Z931,Z6390,Z931,Z931⟩,⟨(R u44 Z2229 44),Z7409,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R Z3208 u94 94),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5350,Z177,Z177⟩,⟨(R (R Z1225 u8 8) u56 56),Z6819,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2537,(R Z7721 u94 94),Z2537,Z2537⟩,Z3568⟩,⟨⟨Z570,Z5579,Z570,Z570⟩,⟨Z1507,(R Z6977 u6 6),Z1507,Z1507⟩,Z2753,Z3886⟩,⟨⟨Z775,Z6014,Z775,Z775⟩,⟨(R u37 Z1880 37),Z7131,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2976 121),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z1001,Z6554,Z1001,Z1001⟩,⟨(R u101 Z2310 101),Z7451,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3267,(R (R (R Z4862 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4945,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1070 85),Z6702,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2368,(R (R Z7503 u35 35) u99 99),Z2368,Z2368⟩,Z3306⟩,⟨⟨(R Z324 u8 8),Z5390,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1330 u10 10),Z6872,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2589,(R (R Z7793 u35 35) u99 99),Z2589,Z2589⟩,Z3663⟩,⟨⟨(R Z669 u69 69),Z5736,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1596 91),(R (R (R Z7008 u6 6) u35 35) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u120 Z2836 120),Z4092⟩,⟨⟨(R Z827 u72 72),(R Z6086 u6 6),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z7318,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R Z3099 u108 108),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5039,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 Z1122 85),Z6736,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2429,Z7646,Z2429,Z2429⟩,Z3384⟩,⟨⟨(R u74 Z489 74),Z5441,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1391 91),(R (R (R Z6923 u6 6) u35 35) u99 99),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2662,Z3757⟩,⟨⟨(R u74 Z715 74),(R Z5780 u36 36),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1653 u94 94),Z7065,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u120 (R u104 Z2905 104) 120),Z4552⟩,⟨⟨Z907,Z6296,Z907,Z907⟩,⟨(R u74 Z2162 74),Z7385,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3150 121),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5317 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,Z6779,Z1182,Z1182⟩,⟨(R u104 Z2463 104),Z7682,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3495⟩,⟨⟨(R u74 Z511 74),Z5518,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1428 91),(R Z6947 u6 6),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2697,Z3859⟩,⟨⟨Z759,Z5860,Z759,Z759⟩,⟨Z1753,Z7092,Z1753,Z1753⟩,(R u121 Z2941 121),Z4672⟩,⟨⟨Z935,(R (R Z6458 u35 35) u99 99),Z935,Z935⟩,⟨(R u44 Z2236 44),Z7430,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3219,(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5363 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 Z1234 120),Z6827,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2557,(R (R Z7739 u35 35) u99 99),Z2557,Z2557⟩,Z3575⟩,⟨⟨(R u74 Z593 74),Z5601,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1515,(R (R Z6982 u6 6) u94 94),Z1515,Z1515⟩,(R Z2778 u38 38),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z789,Z6026,Z789,Z789⟩,⟨(R u101 Z1895 101),Z7135,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2980 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z1013,(R (R Z6586 u35 35) u99 99),Z1013,Z1013⟩,⟨(R u101 Z2317 101),(R (R Z7457 u35 35) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3274,(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5013 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1081 85),(R Z6716 u6 6),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z2379 u102 102),(R Z7512 u94 94),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3313⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z5401,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u91 Z1378 91),Z6876,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2593,Z7837,Z2593,Z2593⟩,Z3719⟩,⟨⟨Z675,Z5751,Z675,Z675⟩,⟨Z1614,(R Z7025 u6 6),Z1614,Z1614⟩,(R u120 Z2841 120),(R Z4276 u36 36)⟩,⟨⟨(R u1 Z833 1),(R Z6098 u6 6),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u121 Z2096 121),Z7339,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3103 u108 108),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5095,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1128 85),Z6742,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2433,(R (R Z7654 u35 35) u99 99),Z2433,Z2433⟩,Z3390⟩,⟨⟨(R u74 Z496 74),Z5458,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1395 27),(R Z6929 u6 6),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u120 Z2678 120),Z3810⟩,⟨⟨Z728,Z5789,Z728,Z728⟩,⟨Z1657,Z7072,Z1657,Z1657⟩,(R u57 Z2929 57),(R Z4568 u36 36)⟩,⟨⟨Z913,Z6334,Z913,Z913⟩,⟨(R Z2196 u35 35),Z7395,(R Z2196 u35 35),(R Z2196 u35 35)⟩,Z3173,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5326,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1193,Z6787,Z1193,Z1193⟩,⟨Z2471,(R Z7696 u94 94),Z2471,Z2471⟩,Z3545⟩,⟨⟨(R u91 Z546 91),Z5530,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1473 u21 21),(R Z6953 u6 6),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u37 Z2714 37),Z3868⟩,⟨⟨Z765,Z5958,Z765,Z765⟩,⟨Z1762,Z7114,Z1762,Z1762⟩,(R u121 Z2945 121),Z4724⟩,⟨⟨(R u91 Z967 91),Z6488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R Z7438 u94 94),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,Z3257,(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5370,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u120 Z1242 120),(R Z6835 u94 94),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2574,Z7756,Z2574,Z2574⟩,Z3599⟩,⟨⟨(R u74 Z605 74),Z5641,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1526,(R (R Z6989 u6 6) u94 94),Z1526,Z1526⟩,(R u120 Z2790 120),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z799 u8 8),(R Z6054 u6 6),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1901 101),(R (R Z7142 u35 35) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z1028,(R (R Z6594 u35 35) u99 99),Z1028,Z1028⟩,⟨Z2329,Z7474,Z2329,Z2329⟩,Z3283,(R (R Z4889 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4902 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1036,Z6668,Z1036,Z1036⟩,⟨(R Z2355 u38 38),Z7480,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u120 Z3295 120)⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5379 u36 36),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6850 u35 35) u99 99),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2582,Z7761,Z2582,Z2582⟩,Z3632⟩,⟨⟨Z648,Z5696,Z648,Z648⟩,⟨(R u91 Z1580 91),(R Z6999 u6 6),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2806,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z806,(R Z6064 u6 6),Z806,Z806⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7168,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5022,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z6722 u6 6) u35 35) u99 99),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2403,(R (R Z7533 u35 35) u99 99),Z2403,Z2403⟩,Z3351⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5416,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1383 91),(R (R (R Z6892 u6 6) u35 35) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2644 u99 99),Z3745⟩,⟨⟨Z701,(R Z5767 u36 36),Z701,Z701⟩,⟨Z1623,(R Z7032 u6 6),Z1623,Z1623⟩,(R u120 (R u104 Z2895 104) 120),Z4444⟩,⟨⟨Z883,(R (R Z6134 u35 35) u99 99),Z883,Z883⟩,⟨Z2117,Z7356,Z2117,Z2117⟩,(R u121 Z3136 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5154 u36 36),Z88,Z88⟩,⟨Z1148,Z6767,Z1148,Z1148⟩,⟨(R u44 Z2441 44),(R (R Z7659 u35 35) u99 99),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3469⟩,⟨⟨(R u74 Z501 74),Z5494,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1421 91),(R Z6936 u6 6),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u120 Z2686 120),Z3817⟩,⟨⟨Z742,Z5817,Z742,Z742⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7080,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2934 121),Z4596⟩,⟨⟨Z925,Z6362,Z925,Z925⟩,⟨(R u44 Z2224 44),Z7405,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3205,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5338,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),Z6801,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2516 121),(R (R (R Z7703 u35 35) u94 94) u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3563⟩,⟨⟨(R u91 Z557 91),(R Z5546 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,(R Z6972 u6 6),Z1502,Z1502⟩,(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨⟨Z772,(R Z5988 u94 94),Z772,Z772⟩,⟨(R u104 Z1863 104),(R Z7124 u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u121 Z2973 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R Z6526 u94 94),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z2291 37),Z7448,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3263,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4942 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1040,Z6690,Z1040,Z1040⟩,⟨Z2362,Z7486,Z2362,Z2362⟩,Z3303⟩,⟨⟨(R Z321 u8 8),Z5383,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6869,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2586,(R (R Z7788 u35 35) u99 99),Z2586,Z2586⟩,Z3639⟩,⟨⟨Z660,(R Z5715 u36 36),Z660,Z660⟩,⟨(R u91 Z1590 91),(R (R (R Z7005 u6 6) u35 35) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2829 u56 56),Z4080⟩,⟨⟨Z822,(R Z6080 u6 6),Z822,Z822⟩,⟨(R u101 Z1999 101),(R Z7309 u94 94),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u44 Z3069 44),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5030,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R Z6728 u6 6),Z1108,Z1108⟩,⟨Z2414,(R (R (R Z7634 u35 35) u94 94) u99 99),Z2414,Z2414⟩,Z3357⟩,⟨⟨(R u65 Z450 65),Z5431,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1388 91),(R Z6920 u6 6),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2649,Z3750⟩,⟨⟨(R u74 Z708 74),(R Z5773 u36 36),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1642,(R Z7057 u94 94),Z1642,Z1642⟩,(R u120 (R u104 Z2901 104) 120),Z4528⟩,⟨⟨Z904,Z6166,Z904,Z904⟩,⟨(R u74 Z2152 74),(R (R Z7364 u35 35) u99 99),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3143 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5215,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1177 85),Z6773,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2448 44),Z7676,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3475⟩,⟨⟨(R u74 Z508 74),Z5500,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1425 91),(R Z6943 u6 6),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u120 Z2691 120),Z3830⟩,⟨⟨Z754,Z5850,Z754,Z754⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7086 u35 35) u99 99),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2938 121),Z4656⟩,⟨⟨Z932,Z6394,Z932,Z932⟩,⟨(R u44 Z2230 44),Z7424,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3209 u94 94),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,Z5352,Z181,Z181⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z6820 u35 35) u99 99),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2541,(R (R Z7735 u35 35) u99 99),Z2541,Z2541⟩,Z3570⟩,⟨⟨(R u44 Z583 44),Z5584,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1511,(R Z6978 u6 6),Z1511,Z1511⟩,(R (R Z2774 u38 38) u56 56),Z3888⟩,⟨⟨Z776,Z6016,Z776,Z776⟩,⟨(R u37 Z1885 37),Z7132,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2977 121),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z1002,Z6558,Z1002,Z1002⟩,⟨(R u101 Z2311 101),Z7452,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3268,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1072 85),Z6704,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z2374,Z7506,Z2374,Z2374⟩,(R u120 Z3307 120)⟩,⟨⟨Z326,Z5394,Z326,Z326⟩,⟨(R u74 Z1347 74),Z6873,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2590,(R (R Z7794 u35 35) u99 99),Z2590,Z2590⟩,Z3665⟩,⟨⟨(R Z670 u69 69),Z5737,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1597 91),(R Z7022 u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2837 120),Z4096⟩,⟨⟨(R Z828 u72 72),(R Z6090 u6 6),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z7333,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,Z3100,(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5041,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),(R Z6737 u94 94),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2430,Z7647,Z2430,Z2430⟩,Z3385⟩,⟨⟨(R u74 Z491 74),Z5442,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1392 91),(R Z6926 u6 6),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R (R Z2670 u36 36) u56 56),Z3787⟩,⟨⟨(R Z721 u94 94),(R Z5786 u36 36),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1654 u94 94),Z7068,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u120 Z2907 120),(R Z4556 u36 36)⟩,⟨⟨Z909,(R Z6306 u94 94),Z909,Z909⟩,⟨(R u74 Z2163 74),Z7386,(R u74 Z2163 74),(R u74 Z2163 74)⟩,Z3158,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1186 85),Z6781,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2464,(R Z7691 u94 94),Z2464,Z2464⟩,Z3510⟩,⟨⟨(R u27 Z528 27),Z5519,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1429 91),(R (R Z6948 u6 6) u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2700,Z3861⟩,⟨⟨Z760,Z5861,Z760,Z760⟩,⟨(R Z1759 u102 102),Z7093,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2942 121),Z4688⟩,⟨⟨(R u27 Z941 27),(R (R Z6460 u35 35) u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2239 44),Z7431,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3234,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5366,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 Z1236 120),(R Z6829 u94 94),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2560,(R (R Z7740 u35 35) u99 99),Z2560,Z2560⟩,Z3591⟩,⟨⟨Z596,Z5605,Z596,Z596⟩,⟨Z1516,(R (R (R (R Z6983 u6 6) u35 35) u94 94) u99 99),Z1516,Z1516⟩,(R (R Z2779 u38 38) u56 56),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨Z793,(R Z6030 u6 6),Z793,Z793⟩,⟨(R u101 Z1896 101),(R (R Z7139 u35 35) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2981 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z6588 u35 35) u99 99),Z1018,Z1018⟩,⟨(R u101 Z2320 101),(R (R Z7458 u35 35) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5014 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1083 85),(R Z6717 u6 6),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z2380 u102 102),(R Z7516 u94 94),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3319⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z5402,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u91 Z1379 91),Z6878,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2601,Z7838,Z2601,Z2601⟩,Z3727⟩,⟨⟨Z681,Z5752,Z681,Z681⟩,⟨Z1617,(R Z7027 u6 6),Z1617,Z1617⟩,Z2858,Z4288⟩,⟨⟨(R u65 Z859 65),(R Z6100 u6 6),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u121 Z2100 121),Z7340,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3106 57),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5100,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1131 85),Z6743,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2435,(R (R Z7655 u35 35) u99 99),Z2435,Z2435⟩,Z3441⟩,⟨⟨(R u74 Z497 74),Z5462,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1396 27),(R Z6930 u6 6),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u120 Z2679 120),Z3811⟩,⟨⟨Z729,Z5790,Z729,Z729⟩,⟨(R Z1658 u94 94),(R (R Z7073 u35 35) u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2930 121),(R Z4572 u36 36)⟩,⟨⟨Z918,Z6340,Z918,Z918⟩,⟨(R (R Z2217 u99 99) u108 108),Z7399,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,Z3174,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5327,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1199,Z6790,Z1199,Z1199⟩,⟨(R u104 Z2475 104),(R (R (R Z7699 u35 35) u94 94) u99 99),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3546⟩,⟨⟨(R u91 Z548 91),Z5537,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1487 85),(R Z6954 u6 6),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 Z2734 101),Z3875⟩,⟨⟨Z766,Z5960,Z766,Z766⟩,⟨(R Z1763 u102 102),Z7115,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2946,Z4727⟩,⟨⟨(R u91 Z970 91),(R Z6494 u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7440 u94 94),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3258,(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5371,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1248 u72 72),(R (R Z6839 u35 35) u99 99),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2577,Z7757,Z2577,Z2577⟩,Z3602⟩,⟨⟨Z608,Z5656,Z608,Z608⟩,⟨(R u27 Z1554 27),(R (R (R Z6992 u6 6) u35 35) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u120 Z2792 120),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),(R Z6056 u6 6),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z7143 u35 35) u99 99),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6598 u35 35) u99 99),Z1029,Z1029⟩,⟨(R Z2350 u38 38),Z7475,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3285 u56 56),(R (R Z4891 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4903 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1037,Z6674,Z1037,Z1037⟩,⟨Z2356,Z7481,Z2356,Z2356⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5380 u36 36),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6851 u35 35) u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2583,(R (R Z7782 u35 35) u99 99),Z2583,Z2583⟩,Z3633⟩,⟨⟨Z654,(R Z5709 u36 36),Z654,Z654⟩,⟨(R u91 Z1584 91),(R Z7000 u6 6),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2817,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z807,(R (R (R Z6066 u6 6) u35 35) u99 99),Z807,Z807⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7297,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6725 u6 6),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2406,(R (R Z7535 u35 35) u99 99),Z2406,Z2406⟩,Z3352⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5417,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1384 91),(R Z6895 u6 6),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2645 u99 99),Z3746⟩,⟨⟨(R u74 Z702 74),(R Z5768 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1626,(R Z7033 u6 6),Z1626,Z1626⟩,(R u120 (R u104 Z2897 104) 120),Z4464⟩,⟨⟨Z885,Z6154,Z885,Z885⟩,⟨(R u44 Z2128 44),Z7357,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z3137 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5198 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R Z6768 u94 94),Z1158,Z1158⟩,⟨(R u44 Z2442 44),Z7673,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3470⟩,⟨⟨(R u74 Z504 74),Z5496,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1422 91),(R (R (R Z6937 u6 6) u35 35) u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2687,Z3818⟩,⟨⟨Z744,Z5820,Z744,Z744⟩,⟨Z1712,Z7083,Z1712,Z1712⟩,(R u121 Z2935 121),Z4624⟩,⟨⟨Z929,(R (R Z6366 u35 35) u99 99),Z929,Z929⟩,⟨(R u44 Z2226 44),Z7407,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R Z3206 u94 94),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5340,Z175,Z175⟩,⟨(R Z1223 u56 56),Z6803,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2519 121),(R (R (R Z7704 u35 35) u94 94) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3564⟩,⟨⟨(R u91 Z558 91),(R Z5548 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1504,(R (R (R Z6973 u6 6) u35 35) u99 99),Z1504,Z1504⟩,(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨⟨Z773,Z5990,Z773,Z773⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z7126 u94 94),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u121 Z2974 121),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),(R (R Z6534 u35 35) u99 99),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z2304 101),Z7449,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3264,(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4943,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z6694,Z1041,Z1041⟩,⟨Z2365,Z7487,Z2365,Z2365⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z322 u8 8),Z5384,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1307,Z6870,Z1307,Z1307⟩,⟨Z2587,(R (R Z7790 u35 35) u99 99),Z2587,Z2587⟩,Z3641⟩,⟨⟨(R Z665 u69 69),Z5732,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1591 91),(R (R (R Z7006 u6 6) u35 35) u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2830 u56 56),(R Z4084 u36 36)⟩,⟨⟨(R Z824 u72 72),(R Z6082 u6 6),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z2000 101),Z7314,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u44 Z3072 44),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5033,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z6729 u6 6),Z1110,Z1110⟩,⟨Z2416,(R Z7640 u94 94),Z2416,Z2416⟩,Z3359⟩,⟨⟨(R u74 Z486 74),Z5432,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1389 91),(R (R Z6921 u6 6) u94 94),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2651,Z3752⟩,⟨⟨(R u74 Z710 74),(R Z5774 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1649,Z7058,Z1649,Z1649⟩,(R u120 (R u104 Z2902 104) 120),Z4544⟩,⟨⟨Z905,Z6248,Z905,Z905⟩,⟨Z2160,(R (R Z7367 u35 35) u99 99),Z2160,Z2160⟩,(R u121 Z3144 121),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1178 85),Z6776,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2451,Z7678,Z2451,Z2451⟩,Z3489⟩,⟨⟨(R u74 Z509 74),Z5509,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1426 91),(R Z6944 u6 6),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u120 Z2692 120),Z3835⟩,⟨⟨Z755,Z5851,Z755,Z755⟩,⟨(R Z1737 u38 38),Z7089,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2939 121),Z4664⟩,⟨⟨Z933,Z6398,Z933,Z933⟩,⟨(R u44 Z2233 44),(R (R Z7425 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3210 u94 94),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5357,Z187,Z187⟩,⟨(R (R Z1227 u8 8) u56 56),Z6823,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2553,(R (R Z7737 u35 35) u99 99),Z2553,Z2553⟩,Z3572⟩,⟨⟨(R u44 Z584 44),Z5591,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1512,(R Z6979 u6 6),Z1512,Z1512⟩,(R (R Z2776 u38 38) u56 56),Z3891⟩,⟨⟨Z777,Z6018,Z777,Z777⟩,⟨(R (R u37 Z1888 37) u38 38),Z7133,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2978 121),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z1005,Z6562,Z1005,Z1005⟩,⟨(R u101 Z2313 101),(R (R Z7455 u35 35) u99 99),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3270,(R (R (R Z4866 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4951,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1073 85),Z6706,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z2376 u102 102),Z7507,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u120 Z3308 120)⟩,⟨⟨Z343,Z5397,Z343,Z343⟩,⟨(R Z1355 u94 94),Z6874,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2591,Z7834,Z2591,Z2591⟩,Z3666⟩,⟨⟨Z671,Z5741,Z671,Z671⟩,⟨(R u91 Z1598 91),(R Z7023 u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2839 120),Z4112⟩,⟨⟨(R Z829 u72 72),(R Z6092 u6 6),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z7337,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,(R Z3101 u108 108),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5078 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1125 85),Z6738,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2431,Z7649,Z2431,Z2431⟩,Z3386⟩,⟨⟨(R u74 Z492 74),Z5443,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1393 91),(R Z6927 u6 6),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2673 u36 36) u56 56),Z3794⟩,⟨⟨Z724,(R Z5787 u36 36),Z724,Z724⟩,⟨(R Z1655 u94 94),Z7070,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2926 57),(R Z4560 u36 36)⟩,⟨⟨Z910,(R Z6308 u94 94),Z910,Z910⟩,⟨(R Z2164 u108 108),Z7389,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3167,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5321,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 Z1188 85),(R Z6782 u94 94),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u104 Z2469 104),(R Z7693 u94 94),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3512⟩,⟨⟨(R u91 Z541 91),Z5521,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),(R Z6949 u6 6),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u37 Z2703 37),Z3864⟩,⟨⟨Z761,Z5862,Z761,Z761⟩,⟨(R Z1760 u102 102),Z7108,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2943 121),Z4704⟩,⟨⟨(R u27 Z945 27),Z6478,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z2242 44),(R Z7434 u94 94),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3245,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5367,Z191,Z191⟩,⟨Z1238,(R (R (R Z6830 u35 35) u94 94) u99 99),Z1238,Z1238⟩,⟨Z2570,Z7754,Z2570,Z2570⟩,Z3593⟩,⟨⟨(R u74 Z602 74),Z5607,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1519,(R (R Z6986 u6 6) u94 94),Z1519,Z1519⟩,Z2784,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z796,(R Z6044 u6 6),Z796,Z796⟩,⟨(R u101 Z1898 101),(R (R Z7140 u35 35) u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2982 121),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z1021,(R (R Z6590 u35 35) u99 99),Z1021,Z1021⟩,⟨(R u101 Z2322 101),(R (R Z7459 u35 35) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3277,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5018 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6719 u6 6),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2381 u102 102),Z7525,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3326⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z5405,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u91 Z1380 91),Z6879,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2618 u35 35),Z7839,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3729⟩,⟨⟨Z687,(R Z5760 u36 36),Z687,Z687⟩,⟨Z1620,(R Z7028 u6 6),Z1620,Z1620⟩,(R u120 (R u104 Z2888 104) 120),Z4305⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6114,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z2106 121),Z7341,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3112 57),(R (R Z4791 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5104,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1133,Z6744,Z1133,Z1133⟩,⟨(R u44 Z2436 44),(R (R Z7656 u35 35) u99 99),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3443⟩,⟨⟨(R u74 Z498 74),(R Z5467 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),(R Z6932 u6 6),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u120 Z2680 120),Z3813⟩,⟨⟨Z732,Z5793,Z732,Z732⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7077,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2931 121),(R Z4580 u36 36)⟩,⟨⟨Z920,Z6342,Z920,Z920⟩,⟨(R Z2219 u108 108),(R Z7400 u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3178,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5329,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1201,Z6794,Z1201,Z1201⟩,⟨(R u104 Z2476 104),(R (R (R Z7700 u35 35) u94 94) u99 99),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3547⟩,⟨⟨(R u91 Z550 91),Z5540,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1493 85),(R Z6955 u6 6),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨⟨Z768,Z5974,Z768,Z768⟩,⟨(R u104 Z1856 104),(R Z7118 u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u57 Z2947 57),Z4731⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6498 u35 35) u94 94) u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2276,(R Z7441 u94 94),Z2276,Z2276⟩,Z3259,(R (R Z4853 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5372,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1254,Z6842,Z1254,Z1254⟩,⟨Z2579,Z7758,Z2579,Z2579⟩,Z3613⟩,⟨⟨(R Z616 u108 108),Z5660,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1558 27),(R Z6995 u6 6),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u120 Z2794 120),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R (R Z6058 u6 6) u94 94),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1972 37),Z7159,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1031,Z6656,Z1031,Z1031⟩,⟨(R Z2351 u38 38),Z7476,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3288 u56 56),(R (R Z4892 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4939,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1038,Z6676,Z1038,Z1038⟩,⟨Z2359,Z7483,Z2359,Z2359⟩,Z3300⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5381 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6853 u35 35) u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2584,(R (R Z7784 u35 35) u99 99),Z2584,Z2584⟩,Z3635⟩,⟨⟨Z656,(R Z5710 u36 36),Z656,Z656⟩,⟨(R u91 Z1585 91),(R (R (R Z7003 u6 6) u35 35) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2824,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z810,(R (R (R Z6068 u6 6) u35 35) u99 99),Z810,Z810⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z7298 u35 35) u99 99),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z3052,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,Z5026,Z35,Z35⟩,⟨Z1095,(R Z6726 u6 6),Z1095,Z1095⟩,⟨Z2411,Z7554,Z2411,Z2411⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5421 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1385 91),(R Z6917 u6 6),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2646 u99 99),Z3747⟩,⟨⟨(R u74 Z704 74),(R Z5771 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1629,(R Z7036 u6 6),Z1629,Z1629⟩,(R u120 Z2898 120),(R Z4516 u36 36)⟩,⟨⟨Z897,Z6158,Z897,Z897⟩,⟨Z2148,Z7359,Z2148,Z2148⟩,(R u121 Z3138 121),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5211,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1175 85),Z6769,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2445,Z7674,Z2445,Z2445⟩,Z3471⟩,⟨⟨(R u74 Z506 74),Z5497,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1423 91),(R Z6940 u6 6),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2688,Z3823⟩,⟨⟨Z752,Z5840,Z752,Z752⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7084 u94 94),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2936 121),Z4640⟩,⟨⟨Z930,Z6378,Z930,Z930⟩,⟨(R u44 Z2227 44),Z7408,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3207 u94 94),(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5341,Z176,Z176⟩,⟨(R (R Z1224 u8 8) u56 56),Z6804,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2523 121),(R Z7719 u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3566⟩,⟨⟨Z565,Z5578,Z565,Z565⟩,⟨Z1506,(R Z6976 u6 6),Z1506,Z1506⟩,(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨⟨Z774,(R (R Z5996 u35 35) u99 99),Z774,Z774⟩,⟨(R u37 Z1879 37),(R (R Z7128 u35 35) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2975 121),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z6536 u35 35) u99 99),Z989,Z989⟩,⟨(R u101 Z2307 101),Z7450,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3265,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4944,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1069 85),Z6698,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z2367,Z7488,Z2367,Z2367⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z323 u8 8),Z5387,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,Z6871,Z1329,Z1329⟩,⟨Z2588,(R (R Z7791 u35 35) u99 99),Z2588,Z2588⟩,Z3661⟩,⟨⟨(R Z666 u69 69),Z5735,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1592 91),(R (R (R Z7007 u6 6) u35 35) u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u120 Z2834 120),Z4088⟩,⟨⟨(R Z825 u72 72),(R Z6084 u6 6),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z7317,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,Z3074,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5036,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,Z6734,Z1113,Z1113⟩,⟨Z2424,(R (R Z7643 u35 35) u99 99),Z2424,Z2424⟩,Z3382⟩,⟨⟨(R u74 Z488 74),Z5440,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1390 91),(R Z6922 u6 6),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2656,Z3756⟩,⟨⟨Z712,(R Z5776 u36 36),Z712,Z712⟩,⟨Z1651,Z7064,Z1651,Z1651⟩,(R u120 (R u104 Z2904 104) 120),Z4548⟩,⟨⟨Z906,Z6294,Z906,Z906⟩,⟨(R u74 Z2161 74),Z7383,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3149 121),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5270 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,Z6777,Z1180,Z1180⟩,⟨(R u44 Z2454 44),Z7679,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3491⟩,⟨⟨(R u74 Z510 74),Z5510,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1427 91),(R Z6945 u6 6),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2693,Z3854⟩,⟨⟨Z758,Z5852,Z758,Z758⟩,⟨Z1752,Z7091,Z1752,Z1752⟩,(R u121 Z2940 121),Z4668⟩,⟨⟨Z934,Z6454,Z934,Z934⟩,⟨(R u44 Z2235 44),Z7428,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3211,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5361,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z6826,Z1232,Z1232⟩,⟨Z2554,(R (R Z7738 u35 35) u99 99),Z2554,Z2554⟩,Z3574⟩,⟨⟨(R u74 Z592 74),Z5596,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1513,(R Z6980 u6 6),Z1513,Z1513⟩,(R (R Z2777 u38 38) u56 56),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z781,Z6022,Z781,Z781⟩,⟨(R u101 Z1894 101),Z7134,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2979 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z1008,Z6566,Z1008,Z1008⟩,⟨(R u101 Z2316 101),(R (R Z7456 u35 35) u99 99),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3271,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5002 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1077 85),Z6710,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z2377 u102 102),Z7509,(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5400,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1377 27),Z6875,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2592,Z7835,Z2592,Z2592⟩,Z3670⟩,⟨⟨Z674,Z5746,Z674,Z674⟩,⟨Z1606,(R Z7024 u6 6),Z1606,Z1606⟩,(R u120 Z2840 120),Z4272⟩,⟨⟨Z830,(R Z6094 u6 6),Z830,Z830⟩,⟨(R u121 Z2093 121),Z7338,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3102 u108 108),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5091,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1127 85),(R (R Z6739 u35 35) u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2432,Z7650,Z2432,Z2432⟩,Z3388⟩,⟨⟨(R u74 Z495 74),Z5452,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1394,(R Z6928 u6 6),Z1394,Z1394⟩,Z2677,Z3799⟩,⟨⟨Z726,(R Z5788 u36 36),Z726,Z726⟩,⟨(R Z1656 u94 94),(R Z7071 u94 94),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2927 57),(R Z4564 u36 36)⟩,⟨⟨Z911,Z6328,Z911,Z911⟩,⟨(R u44 Z2171 44),Z7390,(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3172,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5324,Z141,Z141⟩,⟨(R u85 Z1190 85),(R (R Z6784 u35 35) u99 99),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u104 Z2470 104),(R Z7695 u94 94),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3515⟩,⟨⟨(R u91 Z544 91),Z5529,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1469 u21 21),(R (R (R Z6950 u6 6) u35 35) u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u37 Z2712 37),Z3866⟩,⟨⟨Z764,(R Z5954 u6 6),Z764,Z764⟩,⟨(R Z1761 u102 102),(R (R Z7109 u35 35) u99 99),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2944 121),Z4723⟩,⟨⟨(R u91 Z964 91),Z6482,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z7435 u35 35) u94 94) u99 99),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3247,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5368,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u120 Z1240 120),(R Z6833 u94 94),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2573,Z7755,Z2573,Z2573⟩,Z3596⟩,⟨⟨(R u74 Z603 74),Z5636,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1521,(R (R Z6988 u6 6) u94 94),Z1521,Z1521⟩,Z2788,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),(R Z6046 u6 6),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1899 101),(R (R Z7141 u35 35) u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1027,(R (R Z6592 u35 35) u99 99),Z1027,Z1027⟩,⟨Z2325,(R (R Z7460 u35 35) u99 99),Z2325,Z2325⟩,Z3280,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5020 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z6720 u6 6) u94 94),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2382,Z7526,Z2382,Z2382⟩,Z3339⟩,⟨⟨(R Z352 u69 69),Z5406,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),Z6881,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2641 u99 99),Z7841,(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3742⟩,⟨⟨(R u74 Z698 74),(R Z5761 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1621,(R Z7030 u6 6),Z1621,Z1621⟩,(R u120 (R u104 Z2891 104) 120),Z4308⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6126 u94 94),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 Z2109 121),(R Z7343 u94 94),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z3118 57),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5145,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1140,Z6745,Z1140,Z1140⟩,⟨Z2438,(R (R Z7657 u35 35) u99 99),Z2438,Z2438⟩,Z3446⟩,⟨⟨(R u74 Z499 74),Z5488,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1399 27),(R Z6934 u6 6),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u120 Z2684 120),Z3814⟩,⟨⟨Z733,Z5796,Z733,Z733⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7078,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2932 121),(R Z4584 u36 36)⟩,⟨⟨Z921,Z6354,Z921,Z921⟩,⟨(R (R Z2220 u99 99) u108 108),Z7401,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3181,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5334,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1206,(R Z6795 u94 94),Z1206,Z1206⟩,⟨(R u104 Z2481 104),(R (R (R Z7701 u35 35) u94 94) u99 99),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3550⟩,⟨⟨(R u91 Z554 91),(R Z5544 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1496 u94 94),(R Z6956 u6 6),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u101 Z2738 101),Z3879⟩,⟨⟨Z770,Z5982,Z770,Z770⟩,⟨(R u104 Z1857 104),(R (R (R Z7119 u35 35) u94 94) u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z2950 57),Z4732⟩,⟨⟨(R u91 Z973 91),(R Z6512 u94 94),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z2278 37),(R (R Z7444 u35 35) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260,(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z5376 u36 36),Z290,Z290⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6845,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2580,Z7759,Z2580,Z2580⟩,Z3615⟩,⟨⟨Z640,Z5662,Z640,Z640⟩,⟨(R u27 Z1560 27),(R Z6996 u6 6),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2797,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R Z6060 u6 6) u94 94),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1973 37),Z7162,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1032,Z6660,Z1032,Z1032⟩,⟨(R Z2353 u38 38),Z7477,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3289 u56 56),(R (R Z4893 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20508 ok20508)
