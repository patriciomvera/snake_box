import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s32885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 892973) (lf 9298167905236374257692) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 1044933529236733964) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 1071938082557165588) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980840616371454885892) (lf 878300893987373086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 9297996777246626889772) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 891811144321777712) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023639) (lf 8560289146082511536176) (lf 2023639) (lf 2023639))) (node (node (lf 10805813397) (lf 1026927929907249210) (lf 10805813397) (lf 10805813397)) (node (lf 8389140539) (lf 1080969476167958586) (lf 8389140539) (lf 8389140539)) (node (lf 15369789603) (lf 8560027917512914272268) (lf 15369789603) (lf 15369789603)) (lf 70927023841345)) (node (node (lf 125905692565667) (lf 1144024266716463128) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 1117018065336205412) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 130852890460196) (lf 132506789388489) (lf 132506789388489)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 96768634421388) (lf 9298113863140357341214) (lf 96768634421388) (lf 96768634421388)) (node (lf 6376054855) (lf 12013928496) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011731837104) (lf 792721500716531744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080563207) (lf 1008913530189774888) (lf 2080563207) (lf 2080563207)) (node (lf 466995) (lf 9298167914032467279916) (lf 466995) (lf 466995)) (node (lf 69825498701915) (lf 990900781685899334) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114833147) (lf 1062977062656868420) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966595743) (lf 116561655914580) (lf 14966595743) (lf 14966595743)) (node (lf 8388976669) (lf 8486511182484352008250) (lf 8388976669) (lf 8388976669)) (node (lf 130307766132963) (lf 1152998479011282956) (lf 130307766132963) (lf 130307766132963)) (lf 141304358969569)) (node (node (lf 11745435815) (lf 8264898035527627112476) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9298194957620464107604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876643) (lf 15838576708) (lf 876643) (lf 876643)) (lf 3277117))) (node (node (node (lf 11275534470) (lf 3211649) (lf 11275534470) (lf 11275534470)) (node (lf 130854635823270) (lf 9297996775047603634216) (lf 130854635823270) (lf 130854635823270)) (node (lf 6510256153) (lf 15570108467) (lf 6510256153) (lf 6510256153)) (node (lf 1859763) (lf 9445732852826087604256) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 1035935128222482476) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023615) (lf 1144024268192858158) (lf 2023615) (lf 2023615)) (node (lf 9371950412022486253726) (lf 108861046964236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 1071978764487606352) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 106113677910173) (lf 1008923977362178134) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 1144024269400817728) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 9445795892225754628108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171700928)) (node (node (lf 10920940896786848227366) (lf 6862999529118679597084) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794255) (lf 1135039062526099552) (lf 1794255) (lf 1794255)) (node (lf 130307900350637) (lf 122060555403356) (lf 130307900350637) (lf 130307900350637)) (lf 3162443))) (node (node (node (lf 5436219425) (lf 878296495806578716) (lf 5436219425) (lf 5436219425)) (node (lf 132504104607919) (lf 1135039058768003112) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 1044933529773604884) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 1071946878650286116) (lf 16712114389) (lf 16712114389))) (node (node (lf 102265185861778) (lf 878307492533633076) (lf 102265185861778) (lf 102265185861778)) (node (lf 12416622745) (lf 9298023803242437673012) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 8559955859918876213260) (lf 53332555735073) (lf 53332555735073)) (lf 141304358985967)) (node (node (lf 11208532131) (lf 1144039662764933220) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268019740704) (lf 1144046259633373248) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500754985) (lf 108862389141536) (lf 66527500754985) (lf 66527500754985)) (lf 3440913)) (node (node (lf 8560118009301034123428) (lf 131954818383900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7449862223) (lf 12013633548) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 8117288049742616723476) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277149)))) (node (node (node (node (lf 286727) (lf 3260781) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 9298185919634883772444) (lf 59926672416805) (lf 59926672416805)) (node (lf 5704818709) (lf 1153019920293822476) (lf 5704818709) (lf 5704818709)) (node (lf 141303419363565) (lf 1071938082557263892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339658901) (lf 1035935127282958366) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9298023798844391161900) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 999897535378866224) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956283625) (lf 120952453726276) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832345237) (lf 1135014320964337722) (lf 14832345237) (lf 14832345237)) (node (lf 3959791645) (lf 1135017069743407162) (lf 3959791645) (lf 3959791645)) (node (lf 1876069) (lf 792710504794947596) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 125906229469349) (lf 8265105198911463276568) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463387459588) (lf 138554572865660) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108474212521) (lf 11811815472) (lf 128108474212521) (lf 128108474212521)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 129753983254668) (lf 7822194198753371848744) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951430) (lf 974916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 87966299488288) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893319) (lf 1116999921246863400) (lf 10268893319) (lf 10268893319)) (node (lf 516135) (lf 9298185928430976794668) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 130853897093200) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 999907975236288582) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966841503) (lf 126457260564582) (lf 14966841503) (lf 14966841503)) (node (lf 11658900732827557789724) (lf 9371954898024021098554) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 130307766132901) (lf 8191345237617185357836) (lf 130307766132901) (lf 130307766132901)) (lf 141304358772929)) (node (node (lf 15503515811) (lf 9150341751067296202780) (lf 15503515811) (lf 15503515811)) (node (lf 15570903238) (lf 9372081013107238862932) (lf 15570903238) (lf 15570903238)) (node (lf 16846266603) (lf 120959567364166) (lf 16846266603) (lf 16846266603)) (lf 3440961))) (node (node (node (lf 13423149208) (lf 878296495538143256) (lf 13423149208) (lf 13423149208)) (node (lf 35737416622121) (lf 9150449844055423057960) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549291054145634328) (lf 16577822828) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389599349) (lf 792723699739787300) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715631349909) (lf 1144021519279570988) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361316282518) (lf 1080987067548958766) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 127552744914956) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 1153049056546455632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454623) (lf 1135024766928781398) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 9298113881832055013440) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 9932668948) (lf 131407277777063) (lf 131407277777063)) (lf 3162371)) (node (node (lf 128104447402149) (lf 7084387479601361141788) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 9372081019704308629600) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 140752253354076) (lf 132507057823917) (lf 132507057823917)) (lf 3178833))) (node (node (node (lf 1220755) (lf 109964250284060) (lf 1220755) (lf 1220755)) (node (lf 132504104607913) (lf 1080959579623637036) (lf 132504104607913) (lf 132504104607913)) (node (lf 2056411) (lf 1112510064977739808) (lf 2056411) (lf 2056411)) (node (lf 16980549813) (lf 96762392510512) (lf 16980549813) (lf 16980549813))) (node (node (lf 119859250970770) (lf 1008913530995081268) (lf 119859250970770) (lf 119859250970770)) (node (lf 16711688377) (lf 1135017069340753972) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 6051252709085342334988) (lf 70925010214945) (lf 70925010214945)) (lf 140204578824415)) (node (node (lf 29140078370853) (lf 1144040762276560998) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288670369) (lf 1026937276695609428) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311464) (lf 127554087092256) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3293461)) (node (node (lf 1342130966965370924) (lf 8265096193911231774748) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 130856783569094) (lf 1112477078286237708) (lf 130856783569094) (lf 130856783569094)) (node (lf 13503516619794991923246) (lf 738671708118220820) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 1144046257217454108) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283858) (lf 16577101844) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419363505) (lf 9445723839029763080212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810733705035423890) (lf 878296496611885096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568007182266614972436) (lf 131954818514988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 108863664209988) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 140746078945348) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362510365) (lf 8486457139288823463994) (lf 4362510365) (lf 4362510365)) (node (lf 57731139018789) (lf 8707655913298387664908) (lf 57731139018789) (lf 57731139018789)) (lf 14167680482238421467232)) (node (node (lf 1026919682362613922) (lf 7822131141761518780444) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027736550504854511682) (lf 8265105231896812109908) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835670185) (lf 129754184122416) (lf 136904835670185) (lf 136904835670185)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 11142328850567662002214) (lf 1080958479843557416) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 9076798001593970114710) (lf 655411) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 990879885126402080) (lf 2007251) (lf 2007251))) (node (node (lf 10671546503) (lf 878300894926897196) (lf 10671546503) (lf 10671546503)) (node (lf 1515687) (lf 1144046258291195948) (lf 1515687) (lf 1515687)) (node (lf 123710025097375) (lf 1044956071842349148) (lf 123710025097375) (lf 123710025097375)) (node (lf 2072701) (lf 8781713137456840015942) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749209) (lf 139651400097918) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592303) (lf 1080990366889197626) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041039229092) (lf 9445723834631716569100) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304224686305)) (node (node (lf 8486285992611741450374) (lf 7084324429206577840156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876611) (lf 1080989269256601686) (lf 876611) (lf 876611)) (node (lf 68726792478821) (lf 130855172161606) (lf 68726792478821) (lf 68726792478821)) (lf 3195205))) (node (node (node (lf 11544002701) (lf 963877532842246168) (lf 11544002701) (lf 11544002701)) (node (lf 3288703017) (lf 8412670153098246389800) (lf 3288703017) (lf 3288703017)) (node (lf 6376104027) (lf 17180917811) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 90165322743844) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671595667) (lf 1008913530592428078) (lf 10671595667) (lf 10671595667)) (node (lf 8120639541) (lf 1144046258425413678) (lf 8120639541) (lf 8120639541)) (node (lf 6510338081) (lf 5903624713299868942348) (lf 6510338081) (lf 6510338081)) (node (lf 1153060609606975708) (lf 9445795937305731367006) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 123708011454617) (lf 131956429316192) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 1080987068756918336) (lf 12819226783) (lf 12819226783)) (node (lf 9076870068535266394310) (lf 122055723565076) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 11879653541) (lf 8412553052910864777244) (lf 11879653541) (lf 11879653541)) (node (lf 15906480269) (lf 1144046262049292388) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 129757942218856) (lf 139104127590605) (lf 139104127590605)) (lf 3293521))) (node (node (node (lf 1220629) (lf 1026927927893983260) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880044) (lf 900818893063749676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725987057749) (lf 98417297195044) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298276040562678857908) (lf 990888681219424304) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129505521685) (lf 1116999922052169780) (lf 51129505521685) (lf 51129505521685)) (node (lf 9150449853405299277976) (lf 9298113875234985246772) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 8560009903114404757516) (lf 141302345474209) (lf 141302345474209)) (lf 9445881521099734106334)) (node (node (lf 88253503491431971867082756) (lf 139654084452478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194036617376) (lf 1144030867007455316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608659657) (lf 96768029491236) (lf 128108608659657) (lf 128108608659657)) (lf 3309861)) (node (node (lf 3288703013) (lf 9298113862040845713436) (lf 3288703013) (lf 3288703013)) (node (lf 5839167571) (lf 98415686483980) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 792714902841458708) (lf 132507192058031) (lf 132507192058031)) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 7822257243650597011486) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 16577200160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419314353) (lf 738678304382681120) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 954862087519273109) (lf 878307491728326696) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1098979476296319140) (lf 8265105209906579554348) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811278492) (lf 130853897093188) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 1071977664975962180) (lf 8523849851) (lf 8523849851))) (node (node (lf 1288063580436160534) (lf 131954483134528) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 8389140509) (lf 9371900854828492554298) (lf 8389140509) (lf 8389140509)) (node (lf 107598678076773038304280612) (lf 999876089398984716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002353)) (node (node (lf 3154452519) (lf 9371657643955939688476) (lf 3154452519) (lf 3154452519)) (node (lf 113812943986823) (lf 9150593983432754987092) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 655428) (lf 1925227) (lf 1925227)) (lf 3408183))) (node (node (node (lf 11342651527) (lf 3359103) (lf 11342651527) (lf 11342651527)) (node (lf 1071961176731410598) (lf 8264979106917989695528) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967255) (lf 14764703795) (lf 8120967255) (lf 8120967255)) (node (lf 2056419) (lf 8191345248612301635616) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 1466535) (lf 8264979110216524578862) (lf 1466535) (lf 1466535)) (node (lf 8265145767599913156766) (lf 87970325725196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658067549) (lf 1071977664975962192) (lf 8658067549) (lf 8658067549))) (node (node (lf 4362346521) (lf 131955624009812) (lf 4362346521) (lf 4362346521)) (node (lf 4228341791) (lf 9298276008120105762874) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611172) (lf 8707908114877520871436) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141303956250817)) (node (node (lf 57728185999397) (lf 9150359765465805717532) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679555) (lf 9298185957018279116896) (lf 1679555) (lf 1679555)) (node (lf 1639378441399517228) (lf 15570108496) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3342661))) (node (node (node (lf 112161730035853) (lf 1135014318682636312) (lf 112161730035853) (lf 112161730035853)) (node (lf 106114751783085) (lf 1080989266169593896) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967087323) (lf 891811142442729492) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 8707755005684329529380) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698127507) (lf 1116999921649516590) (lf 14698127507) (lf 14698127507)) (node (lf 8120639529) (lf 1080966177230372916) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 7305577262904345001996) (lf 6510321745) (lf 6510321745)) (lf 2089087)) (node (node (lf 1008911880453079192) (lf 1035953271707844708) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362477601) (lf 1080989267780206656) (lf 4362477601) (lf 4362477601)) (node (lf 9076870067985174806694) (lf 140747421515796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260685)) (node (node (lf 12416589993) (lf 9150449837458353291292) (lf 12416589993) (lf 12416589993)) (node (lf 6376005711) (lf 1144050660901109880) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368016167116) (lf 140753327095916) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490139))) (node (node (node (lf 83417800140907063963435012) (lf 1135014318951071772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434227) (lf 7084387488397454164012) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 1071955128611618852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974935) (lf 1071953475720052784) (lf 974935) (lf 974935))) (node (node (lf 1946329101) (lf 109964250529850) (lf 1946329101) (lf 1946329101)) (node (lf 137451705688242) (lf 1117024661063794740) (lf 137451705688242) (lf 137451705688242)) (node (lf 140752589668512) (lf 7305649320498383061004) (lf 140752589668512) (lf 140752589668512)) (lf 9408965512754617893054)) (node (node (lf 95119098552483) (lf 9298023787849274884120) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 131956429357152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132506789404841) (lf 120957285662756) (lf 132506789404841) (lf 132506789404841)) (lf 3424553)) (node (node (lf 368677) (lf 9371909845535072895004) (lf 368677) (lf 368677)) (node (lf 14698602707) (lf 990890333708189708) (lf 14698602707) (lf 14698602707)) (node (lf 140203773255855) (lf 81369229721620) (lf 140203773255855) (lf 140203773255855)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 9371954881531346681884) (lf 7315234829) (lf 7315234829)) (node (lf 5704933445) (lf 1062947927746248716) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762097385646) (lf 990873288056635412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840616371656237060) (lf 878307491057238046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 8265006130714777223212) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 98418102501424) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 8781650074967428808752) (lf 2039929) (lf 2039929))) (node (node (lf 10805813389) (lf 1035935129162006586) (lf 10805813389) (lf 10805813389)) (node (lf 3959857197) (lf 9298023806540972556346) (lf 3959857197) (lf 3959857197)) (node (lf 15772475619) (lf 8707601870102859120652) (lf 15772475619) (lf 15772475619)) (lf 70927023808609)) (node (node (lf 125906229436579) (lf 7896161310237346398232) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 1144039663100477540) (lf 1728707) (lf 1728707)) (node (lf 132506789388457) (lf 140748495257636) (lf 132506789388457) (lf 132506789388457)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3539315) (lf 4630618117) (lf 4630618117)) (node (lf 129754184655012) (lf 1080987066475216926) (lf 129754184655012) (lf 129754184655012)) (node (lf 5839052823) (lf 16577331248) (lf 5839052823) (lf 5839052823)) (node (lf 1153054011731804336) (lf 8117360113933724549152) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5838725143) (lf 1026927928699289640) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 8486529189186280128556) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 120958292295760) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 1071984262045827140) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606352326807) (lf 117661167542358) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658630516849915559964) (lf 1080987068354265146) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 128108474425509) (lf 8560181039900245147660) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969537)) (node (node (lf 11342766215) (lf 8412471988117571960860) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 1135039061720793172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007723) (lf 15972810820) (lf 1007723) (lf 1007723)) (lf 3309885))) (node (node (node (lf 13423018118) (lf 3309953) (lf 13423018118) (lf 13423018118)) (node (lf 1450033) (lf 8412580081105698816040) (lf 1450033) (lf 1450033)) (node (lf 8120868889) (lf 15570722920) (lf 8120868889) (lf 8120868889)) (node (lf 1728691) (lf 9445804910420125663264) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 131954482970668) (lf 10268893333) (lf 10268893333)) (node (lf 1368215) (lf 1080980470479093806) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 9395896332) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 1153043558988234832) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863954589) (lf 1035945575126450262) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 8412670166292385923136) (lf 12953575611) (lf 12953575611)) (node (lf 108203214755541699262988326) (lf 87970862596116) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 9482770506746634698944)) (node (node (lf 10920940896786848227364) (lf 7084360458003596869660) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925327) (lf 1144046261780856928) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 127558113624156) (lf 139104127639725) (lf 139104127639725)) (lf 3195211))) (node (node (node (lf 149536802865164) (lf 878297595318222876) (lf 149536802865164) (lf 149536802865164)) (node (lf 106114751766697) (lf 1144046258022760488) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 1112485875721568288) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 8191345250811324891172) (lf 16712114357) (lf 16712114357))) (node (node (lf 119857371906194) (lf 109964250480692) (lf 119857371906194) (lf 119857371906194)) (node (lf 16711622837) (lf 954873084245606452) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 8707529812508821061644) (lf 70925010313249) (lf 70925010313249)) (lf 141304358887647)) (node (node (lf 15235063971) (lf 131956831969382) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 9298276011418640646208) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738601) (lf 10738073632) (lf 66527500738601) (lf 66527500738601)) (lf 3490065)) (node (node (lf 3959808045) (lf 1117002669220626460) (lf 3959808045) (lf 3959808045)) (node (lf 14966972615) (lf 9396215820) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007367613317292) (lf 8560009907512451268628) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293533)))) (node (node (node (node (lf 548871) (lf 3309933) (lf 548871) (lf 548871)) (node (lf 3288702989) (lf 1080990364875931676) (lf 3288702989) (lf 3288702989)) (node (lf 51132995510293) (lf 9932529684) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107185) (lf 1153002877057892372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525703317) (lf 131954482855966) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639445) (lf 9371810775139363586092) (lf 3825639445) (lf 3825639445)) (node (lf 123709890928797) (lf 1044933531652653104) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956185273) (lf 122052099571780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345229) (lf 1144021520219095098) (lf 14832345229) (lf 14832345229)) (node (lf 8389091373) (lf 1144024268998164538) (lf 8389091373) (lf 8389091373)) (node (lf 59930162520133) (lf 792710505600253964) (lf 59930162520133) (lf 59930162520133)) (lf 70926889590849)) (node (node (lf 125906229502117) (lf 1080981568514342936) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259480481796) (lf 139654084493438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803273) (lf 120958090969136) (lf 136905372803273) (lf 136905372803273)) (lf 3326251))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 8264916056523206393896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 2023492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 990879885126303776) (lf 2023669) (lf 2023669))) (node (node (lf 14429659287) (lf 1135014319756378152) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 1080990365949673516) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105784551419033653416149022) (lf 135805658841168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816699) (lf 1062958370958999622) (lf 17114816699) (lf 17114816699))) (node (node (lf 999903581619609750) (lf 16107765955) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11658900736126092673052) (lf 8486529196882861523002) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 134705812644005) (lf 8560280119092047478796) (lf 134705812644005) (lf 134705812644005)) (lf 141304224751857)) (node (node (lf 11745419399) (lf 9297915703657241051164) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 1080987070233313366) (lf 647235) (lf 647235)) (node (lf 16040943843) (lf 122059079008326) (lf 16040943843) (lf 16040943843)) (lf 3522881))) (node (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 131954818482216) (lf 3288719401) (lf 3288719401)) (node (lf 1549304248956272664) (lf 15972810803) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8121131109) (lf 8117360116132747804708) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 878300895061114926) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 9150611976940543574062) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 129751768203276) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664527069) (lf 1153051255569743952) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 106113677893785) (lf 1144031966183538774) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 1080981571198697536) (lf 12819325103) (lf 12819325103)) (node (lf 128108608413863) (lf 108861583835156) (lf 128108608413863) (lf 128108608413863)) (lf 3227907)) (node (node (lf 11879653543) (lf 900822190524940316) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398220994) (lf 1080990369707769956) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091597) (lf 127558247841886) (lf 139104396091597) (lf 139104396091597)) (lf 3211601))) (node (node (node (lf 14161191059) (lf 954870333855924252) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544936) (lf 9371729710346070769708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 792723697793630244) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 990888681219326000) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 1144024268595511348) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 6493974566855176880140) (lf 141302345490653) (lf 141302345490653)) (lf 140204578824383)) (node (node (lf 55528357437477) (lf 136355549569144) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197695665) (lf 131955624050772) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843598295080) (lf 129753110380576) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3359007)) (node (node (lf 1342130966965354530) (lf 8412670146501176623132) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510223439) (lf 806234502648332300) (lf 6510223439) (lf 6510223439)) (node (lf 13503584176538449985582) (lf 8117306064141126238228) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 7315234853) (lf 9298275991627431346204) (lf 7315234853) (lf 7315234853)) (node (lf 120960574963860) (lf 10737836064) (lf 120960574963860) (lf 120960574963860)) (node (lf 141303419347177) (lf 9445732846229017837588) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954848893111279762) (lf 878297596123529256) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101716973625493) (lf 1117002670294368300) (lf 101716973625493) (lf 101716973625493)) (node (lf 9298167940976811344076) (lf 12013142084) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1121531563521933496) (lf 999920069864292420) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 1008913531800387648) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140533) (lf 1080980471284400186) (lf 8389140533) (lf 8389140533)) (node (lf 64328745918533) (lf 8781442889593360089100) (lf 64328745918533) (lf 64328745918533)) (lf 14167680482238152835136)) (node (node (lf 1026919682631049378) (lf 7895918118056491204636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664488512300269574) (lf 1080981572540874836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579048063144) (lf 130853695766576) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 131403519221927) (lf 8412499016312405999656) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510272597) (lf 1466448) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 999887084515360800) (lf 2007219) (lf 2007219))) (node (node (lf 14429708439) (lf 878304193461829676) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 9298276000423524368428) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 1071977669606621276) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615725) (lf 999920069864292432) (lf 8389615725) (lf 8389615725))) (node (node (lf 4362346527) (lf 963886881576763476) (lf 4362346527) (lf 4362346527)) (node (lf 4362592287) (lf 9298194943326812946490) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070778040484) (lf 8560289126291302236172) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224686273)) (node (node (lf 1384489) (lf 900814493943431196) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1117024663345496150) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 140750776959046) (lf 68726792429613) (lf 68726792429613)) (lf 3227973))) (node (node (node (lf 13691486349) (lf 1008913529116033048) (lf 13691486349) (lf 13691486349)) (node (lf 4362477613) (lf 9298113868637915480104) (lf 4362477613) (lf 4362477613)) (node (lf 6376087635) (lf 17181892736) (lf 6376087635) (lf 6376087635)) (node (lf 8389566549) (lf 990882084149559332) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550660253) (lf 1026927929101942830) (lf 12550660253) (lf 12550660253)) (node (lf 4362543145) (lf 7084387492795500675124) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329681) (lf 6051198665889813790732) (lf 70925010329681) (lf 70925010329681)) (node (lf 1153060609606910172) (lf 8781713156148537688168) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 864779649745649816) (lf 1117015865977405536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 9150593972437638709312) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 127553281785876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178765)) (node (node (lf 128104984289445) (lf 9150422815860589019164) (lf 128104984289445) (lf 128104984289445)) (node (lf 129757137707148) (lf 9298276031209849946212) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127590573) (lf 130857453863016) (lf 139104127590573) (lf 139104127590573)) (lf 3342673))) (node (node (node (lf 29139004497941) (lf 1035935127148740636) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080969475564880040) (lf 8264952087519248678956) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332555767837) (lf 135800692539428) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 999895880608383024) (lf 991351) (lf 991351))) (node (node (lf 2214830093) (lf 1135014320561684532) (lf 2214830093) (lf 2214830093)) (node (lf 1531963) (lf 1080987067951611956) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 8707583855704349605900) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099734106302)) (node (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 1008923977697722454) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108608659625) (lf 11006410788) (lf 128108608659625) (lf 128108608659625)) (lf 3326245)) (node (node (lf 401453) (lf 9371900838335818137628) (lf 401453) (lf 401453)) (node (lf 6107603027) (lf 135799081828364) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 792714903646765076) (lf 140203907735727) (lf 140203907735727)) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 130304007577765) (lf 8264979101420431556638) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283796) (lf 11006271524) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153054011731837160) (lf 738678305187987488) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 109964250382376) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 8412724198492798189612) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9298154428528259072156) (lf 135805658841156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615675) (lf 1044957166320730180) (lf 8389615675) (lf 8389615675))) (node (node (lf 10551960982613844549654) (lf 1116999922857476160) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 3557138461) (lf 8265105217603160948794) (lf 3557138461) (lf 3557138461)) (node (lf 107598382910851810972958756) (lf 1044912086343778316) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304359002337)) (node (node (lf 6912548903) (lf 6862945485923151052828) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 9298167936022699835476) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 14764703812) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 13490135175) (lf 3383707) (lf 13490135175) (lf 13490135175)) (node (lf 130853696299174) (lf 8412553059507934543912) (lf 130853696299174) (lf 130853696299174)) (node (lf 6510272537) (lf 14765416540) (lf 6510272537) (lf 6510272537)) (node (lf 2056403) (lf 8560280130087163756576) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 963877534184423468) (lf 1677910037) (lf 1677910037)) (node (lf 1466519) (lf 9150422825756193669166) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194654) (lf 90169349013516) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8389501021) (lf 1153042459476590672) (lf 8389501021) (lf 8389501021))) (node (node (lf 6509830169) (lf 1117009268907638868) (lf 6509830169) (lf 6509830169)) (node (lf 8523341883) (lf 954873085050912832) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 8781695091172493295628) (lf 1892455) (lf 1892455)) (lf 141303956119745)) (node (node (lf 89464347826477860678582308) (lf 8264925057125391384604) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 1080990369439334496) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845590572) (lf 15838576720) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 3288604685) (lf 1144021517937393688) (lf 3288604685) (lf 3288604685)) (node (lf 132503030849709) (lf 1080990365681238056) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853203) (lf 98416223453204) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 990882084149657636) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550660243) (lf 1135014320159031342) (lf 12550660243) (lf 12550660243)) (node (lf 8120639513) (lf 9297996781644673400884) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 666609716033650700) (lf 8657838173) (lf 8657838173)) (lf 70927023726687)) (node (node (lf 1008911880453062808) (lf 131956697751652) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8657575985) (lf 1080990367291850816) (lf 8657575985) (lf 8657575985)) (node (lf 1908841) (lf 90170691190816) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 128105521225897) (lf 9298023790048298139676) (lf 128105521225897) (lf 128105521225897)) (node (lf 7449747535) (lf 1144052859924365436) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167084) (lf 140753461313646) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178845))) (node (node (node (lf 83418980732527781374738436) (lf 1144021518205829148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 8264979109117012951084) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 1153019921904435236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2040055) (lf 8560280138883256778800) (lf 2040055) (lf 2040055))) (node (node (lf 51129237020685) (lf 954870335869190202) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362559541) (lf 1135039059573309492) (lf 4362559541) (lf 4362559541)) (node (lf 140752589652128) (lf 738667310071709708) (lf 140752589652128) (lf 140752589652128)) (lf 2105473)) (node (node (lf 99517145063587) (lf 963880281621315608) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027619828400288) (lf 1117015866312949856) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136904835915977) (lf 122056797306916) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 3020201997) (lf 8412724189696705167388) (lf 3020201997) (lf 3020201997)) (node (lf 14430134419) (lf 1112510063635562508) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017742) (lf 990873288056537108) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 6241820741) (lf 1071955127001006092) (lf 6241820741) (lf 6241820741)) (node (lf 9372022478413690945710) (lf 999880487445594132) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190675) (lf 109964250300446) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466531) (lf 1080969475228434476) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 135801497845808) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034793) (lf 8707908134668730171440) (lf 8658034793) (lf 8658034793))) (node (node (lf 14832378013) (lf 131954483085370) (lf 14832378013) (lf 14832378013)) (node (lf 3959857181) (lf 954873084648259642) (lf 3959857181) (lf 3959857181)) (node (lf 15504007331) (lf 8781388846397831544844) (lf 15504007331) (lf 15504007331)) (lf 70927023808577)) (node (node (lf 99517413531813) (lf 8265096191712208519192) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 1144040762612105318) (lf 1859779) (lf 1859779)) (node (lf 136904835899593) (lf 11811717168) (lf 136904835899593) (lf 136904835899593)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693858444) (lf 9298167906335885885470) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976631495) (lf 557107) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153054011597586608) (lf 8191147090228696973344) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10268893331) (lf 1035935127954047016) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 1080989266438029356) (lf 516147) (lf 516147)) (node (lf 53332690001951) (lf 127555362160720) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 1153049056546455620) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365609119) (lf 123158725681248) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126495391788) (lf 9150593969139103825978) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 130307497681061) (lf 1044912086343876620) (lf 130307497681061) (lf 130307497681061)) (lf 141304358904033)) (node (node (lf 15503532199) (lf 8486258964412544385052) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 1144046260975550548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 17180917828) (lf 16040960235) (lf 16040960235)) (lf 3326269))) (node (node (node (lf 13423149190) (lf 878287699444989976) (lf 13423149190) (lf 13423149190)) (node (lf 26941189365801) (lf 8486367057400671240232) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967193) (lf 16577790056) (lf 8120967193) (lf 8120967193)) (node (lf 9224480056518695862450) (lf 792723698934480932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 1116999921515298860) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 9298113871936450363438) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 120955675049996) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 1062977062656868432) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910169) (lf 131955758227542) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 1080980471687053376) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 90169885884436) (lf 131407277777123) (lf 131407277777123)) (lf 9482770504547611443392)) (node (node (lf 97318121824421) (lf 900818891990007836) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794243) (lf 9298276029010826690656) (lf 1794243) (lf 1794243)) (node (lf 139104396091621) (lf 129757136912476) (lf 139104396091621) (lf 139104396091621)) (lf 3260747))) (node (node (node (lf 1204243) (lf 878304192388087836) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 9372062974519473537064) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827035) (lf 98417028759584) (lf 1827035) (lf 1827035)) (node (lf 16980549861) (lf 8781641061171104284708) (lf 16980549861) (lf 16980549861))) (node (node (lf 119859250970780) (lf 954870335466537012) (lf 119859250970780) (lf 119859250970780)) (node (lf 12953526441) (lf 1026930678283665460) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 8781316788803793485836) (lf 8657838161) (lf 8657838161)) (lf 141304358887615)) (node (node (lf 1017911383462019235) (lf 1117019164512288870) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744817) (lf 963886881912307796) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621361843598311524) (lf 120957017227296) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3227925)) (node (node (lf 1342104577880981538) (lf 1135017067730141212) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16040714439) (lf 16577036300) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 7315267629) (lf 9150620974244193681436) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785941) (lf 12013699092) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363561) (lf 8191345242015231868948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136316053) (lf 1116999920575774750) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 963880282963492908) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218701) (lf 1062947930162167856) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284712) (lf 127550328799300) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223348365) (lf 109964250579008) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389091357) (lf 8265096210403906191418) (lf 8389091357) (lf 8389091357)) (node (lf 59930430971973) (lf 8117360102938608271372) (lf 59930430971973) (lf 59930430971973)) (lf 70926889394241)) (node (node (lf 810742502202319010) (lf 9150548914451132366872) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953940565910645915652) (lf 1144050658216755320) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803241) (lf 122057602613296) (lf 136905372803241) (lf 136905372803241)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8412490009113151242280) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 13289021510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 1062937480237973536) (lf 2056437) (lf 2056437))) (node (node (lf 10671546515) (lf 1144021519011135528) (lf 10671546515) (lf 10671546515)) (node (lf 1515699) (lf 1117024660526923820) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 140749501890640) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846250171) (lf 1071965570347958342) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 136352865214584) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 134706081079461) (lf 8707854071681992327180) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 15503581351) (lf 6641602571436743295004) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 9150593984532266614870) (lf 745551) (lf 745551)) (node (lf 16846282987) (lf 127556637229126) (lf 16846282987) (lf 16846282987)) (lf 3547567))) (node (node (node (lf 3020136461) (lf 109964250251288) (lf 3020136461) (lf 3020136461)) (node (lf 4362477615) (lf 1144024267790204968) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248956256280) (lf 15973376110) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8121131093) (lf 8191147092427720228900) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416458905) (lf 878307492130979886) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 1080990366083891246) (lf 3825639465) (lf 3825639465)) (node (lf 6510338129) (lf 130851279847436) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513900345131228) (lf 9445732885811436437596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863938201) (lf 1026943873429831776) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 9298122889031309770816) (lf 12819325087) (lf 12819325087)) (node (lf 131407143526599) (lf 9932767252) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 15637749927) (lf 7822257242551085383708) (lf 15637749927) (lf 15637749927)) (node (lf 15906611405) (lf 1117024664285020260) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 129757271130206) (lf 139104396091565) (lf 139104396091565)) (lf 3244369))) (node (node (node (lf 1237139) (lf 963877533110681628) (lf 1237139) (lf 1237139)) (node (lf 8855301943827497320616) (lf 6862999537914772619308) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555817045) (lf 806241101328810020) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443547829) (lf 1044931877553078320) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888187405) (lf 1035935128759353396) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 8412670159695316156468) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 720652911562194956) (lf 123710025212065) (lf 123710025212065)) (lf 140204578693311)) (node (node (lf 55528894308389) (lf 138554572824700) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695649) (lf 1117009269243183188) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404901) (lf 130852622024736) (lf 132506789404901) (lf 132506789404901)) (lf 3440927)) (node (node (lf 1342130966965370914) (lf 1080980469271134236) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 184724396580942) (lf 806241099718197260) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 8191093040436098662420) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 9372062967922403770396) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 12013797408) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 9445777882225291624468) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087250813074) (lf 878300894658461736) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 8412670155297269645356) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265136760400524181660) (lf 135804584968260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315186360) (lf 1044956066809086020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489035404) (lf 1026927930309902400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362444829) (lf 9150539925943575281722) (lf 4362444829) (lf 4362444829)) (node (lf 59930162274341) (lf 891789696731480076) (lf 59930162274341) (lf 59930162274341)) (lf 14167680481138641207360)) (node (node (lf 1026919682631073957) (lf 8264852999531353325596) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027736546106338197510) (lf 9150548947436481200212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579047833768) (lf 140749300564016) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 131404458762415) (lf 1080959579355201576) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 974928) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 1044923081460154400) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 14429642887) (lf 14429642887)) (node (lf 2023609) (lf 9372062976718496792620) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 1153042462899437660) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492573) (lf 1044956066809086032) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6509830175) (lf 1008922877850550356) (lf 6509830175) (lf 6509830175)) (node (lf 8523358271) (lf 1117024661466447930) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 8781650055176219508748) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224555201)) (node (node (lf 57727112241189) (lf 8412490002516081475612) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188972610) (lf 1144046261109768278) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399517284) (lf 14764703824) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260741))) (node (node (node (lf 13691617421) (lf 131954482806808) (lf 13691617421) (lf 13691617421)) (node (lf 4362477609) (lf 1080987067146305576) (lf 4362477609) (lf 4362477609)) (node (lf 8255168603) (lf 806234503185203220) (lf 8255168603) (lf 8255168603)) (node (lf 8389566517) (lf 1062939679261229092) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698143901) (lf 1035935128356700206) (lf 14698143901) (lf 14698143901)) (node (lf 8120705081) (lf 900822192135553076) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 6493920523659648335884) (lf 53332689952801) (lf 53332689952801)) (lf 1139548161054703836)) (node (node (lf 1008894837821505688) (lf 1135030264486920288) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 9298167925027583557696) (lf 17114325151) (lf 17114325151)) (node (lf 9076843046387410583718) (lf 129752305074196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195149)) (node (node (lf 12416524453) (lf 900825489059872796) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 1117024664419237990) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 140753058660456) (lf 130307497500845) (lf 130307497500845)) (lf 3211609))) (node (node (node (lf 46732801155093) (lf 131954482839580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564863656) (lf 8412526040109193527340) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725987057693) (lf 990890335318802468) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 1044931877553176624) (lf 1040503) (lf 1040503))) (node (node (lf 51129505521677) (lf 1144021519816441908) (lf 51129505521677) (lf 51129505521677)) (node (lf 516155) (lf 9298167918430513791028) (lf 516155) (lf 516155)) (node (lf 123709958095008) (lf 6493992581253686394892) (lf 123709958095008) (lf 123709958095008)) (lf 9445881521099733975230)) (node (node (lf 88255274414894044026257412) (lf 1144050657881211000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 1117010368754810966) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803303) (lf 108862657576996) (lf 136905372803303) (lf 136905372803303)) (lf 3375401)) (node (node (lf 3288702989) (lf 8265105201110486532124) (lf 3288702989) (lf 3288702989)) (node (lf 14430150867) (lf 98415686582284) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 8117360107336654782484) (lf 140203773485231) (lf 140203773485231)) (lf 3359079)))) (node (node (node (node (lf 106663500726406) (lf 3391859) (lf 106663500726406) (lf 106663500726406)) (node (lf 130304007577741) (lf 1035937876062027806) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 12013830180) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 8707601881097975398432) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080579607) (lf 954870334661230632) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 1080987067414741036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 140749501890628) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833435) (lf 1071978764487606340) (lf 8523833435) (lf 8523833435))) (node (node (lf 10805829783) (lf 1135014321366990912) (lf 10805829783) (lf 10805829783)) (node (lf 8389042221) (lf 9150548933142830039098) (lf 8389042221) (lf 8389042221)) (node (lf 107598678058756990325784612) (lf 1062926485121695756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 141304359002305)) (node (node (lf 6912598055) (lf 7084306414808068325404) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 1080989269122383956) (lf 127007083520135) (lf 127007083520135)) (node (lf 893035) (lf 14898937924) (lf 893035) (lf 893035)) (lf 3473719))) (node (node (node (lf 13490266247) (lf 3408255) (lf 13490266247) (lf 13490266247)) (node (lf 130854635831471) (lf 1080966176425066536) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120885273) (lf 14764925020) (lf 8120885273) (lf 8120885273)) (node (lf 2056371) (lf 9445723845626832846880) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 1008913530458210348) (lf 2214797333) (lf 2214797333)) (node (lf 1564839) (lf 1080969475362652206) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161129118) (lf 96766418878476) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419804) (lf 1044957166320730192) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6510092321) (lf 1135023667417153620) (lf 6510092321) (lf 6510092321)) (node (lf 4228243487) (lf 131954818678848) (lf 4228243487) (lf 4228243487)) (node (lf 61029942616135) (lf 9445777877827245113356) (lf 61029942616135) (lf 61029942616135)) (lf 141303419248833)) (node (node (lf 10920940892388331929636) (lf 8412499009715336232988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925325) (lf 9298194964217533874272) (lf 1925325) (lf 1925325)) (node (lf 1639378441399468076) (lf 15972810832) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3211591))) (node (node (node (lf 5436088333) (lf 878288799225069596) (lf 5436088333) (lf 5436088333)) (node (lf 106114751783081) (lf 9298194933431208296488) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846135515) (lf 990890334245060628) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 999889283538616356) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698143891) (lf 1144021519413788718) (lf 14698143891) (lf 14698143891)) (node (lf 12953526453) (lf 8265006135112823734324) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 8117234002149041668108) (lf 6510321697) (lf 6510321697)) (lf 115457138711704186634747966)) (node (node (lf 1335331) (lf 1117018065000661092) (lf 1335331) (lf 1335331)) (node (lf 8657575969) (lf 1117024661869101120) (lf 8657575969) (lf 8657575969)) (node (lf 66527500755045) (lf 96767761055776) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 15637815465) (lf 9371810766343270563868) (lf 15637815465) (lf 15637815465)) (node (lf 6375989319) (lf 2023475) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 6051252713483388846100) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3195229))) (node (node (node (lf 83418980840616371656237074) (lf 878294296917508126) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 417827) (lf 8412553061706957799468) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 98418102403120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089207) (lf 8707854091473201627184) (lf 2089207) (lf 2089207))) (node (node (lf 6241361941) (lf 963877535123947578) (lf 6241361941) (lf 6241361941)) (node (lf 4362559533) (lf 1144046258828066868) (lf 4362559533) (lf 4362559533)) (node (lf 6913040483) (lf 8117306059743079727116) (lf 6913040483) (lf 6913040483)) (lf 70927023841401)) (node (node (lf 125905424130211) (lf 1008916277895102488) (lf 125905424130211) (lf 125905424130211)) (node (lf 565315) (lf 1144037464077221984) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 127554355527716) (lf 128108608430249) (lf 128108608430249)) (lf 3506473)) (node (node (lf 7315234853) (lf 1080987066340999196) (lf 7315234853) (lf 7315234853)) (node (lf 14698569875) (lf 999897532962947084) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 999880487445495828) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241820693) (lf 1112519959240359948) (lf 6241820693) (lf 6241820693)) (node (lf 132507192107241) (lf 1062930883168305172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626131) (lf 1008913529518686238) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 9150449846254446313516) (lf 1466515) (lf 1466515)) (node (lf 123709890928845) (lf 990890336124108848) (lf 123709890928845) (lf 123709890928845)) (node (lf 113643749955258445950943288) (lf 990900775847247940) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312397) (lf 1116999922454822970) (lf 10537312397) (lf 10537312397)) (node (lf 8389091381) (lf 1117002671233892410) (lf 8389091381) (lf 8389091381)) (node (lf 8634112179769926238370) (lf 9445471633052583362572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 125905692598437) (lf 9150539907251877609496) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487139394) (lf 136355549610104) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835899561) (lf 108863462883376) (lf 136904835899561) (lf 136904835899561)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 129754184654988) (lf 1144046257351671838) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609976533143) (lf 1466436) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 8707655924293503942688) (lf 958563) (lf 958563))) (node (node (lf 10671562903) (lf 131954482937896) (lf 10671562903) (lf 10671562903)) (node (lf 417831) (lf 9150611975841031946284) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 129754385449040) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 990900775847329862) (lf 17114816747) (lf 17114816747))) (node (node (lf 14966579351) (lf 125357748936804) (lf 14966579351) (lf 14966579351)) (node (lf 11658900736126495326236) (lf 9298167921729048674362) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 134706081112293) (lf 1071933684510752780) (lf 134706081112293) (lf 134706081112293)) (lf 141304358904001)) (node (node (lf 11745419427) (lf 1080956280014962716) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 9298276022413756923988) (lf 15638012103) (lf 15638012103)) (node (lf 15906726115) (lf 13288210502) (lf 15906726115) (lf 15906726115)) (lf 3350935))) (node (node (node (lf 109962438312070) (lf 878294296514854936) (lf 109962438312070) (lf 109962438312070)) (node (lf 3288719405) (lf 1080969474959999016) (lf 3288719405) (lf 3288719405)) (node (lf 1549304248956272724) (lf 15839158380) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2007157) (lf 7305703376888051138596) (lf 2007157) (lf 2007157))) (node (node (lf 10805780629) (lf 1135014320024813612) (lf 10805780629) (lf 10805780629)) (node (lf 2023575) (lf 8412724199592309817390) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 122055186694156) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 1071984262045827152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954585) (lf 1117010368419266646) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 9150539929242110165056) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 96766955749396) (lf 131407277777095) (lf 131407277777095)) (lf 9482761497348356702400)) (node (node (lf 11342766245) (lf 1080962877084827676) (lf 11342766245) (lf 11342766245)) (node (lf 1925315) (lf 9372063005305799114848) (lf 1925315) (lf 1925315)) (node (lf 132507057823949) (lf 130856648556636) (lf 132507057823949) (lf 132507057823949)) (lf 3342667))) (node (node (node (lf 10134659219) (lf 878307490923020316) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 7822203208151649861676) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794259) (lf 135800424103968) (lf 1794259) (lf 1794259)) (node (lf 16980549845) (lf 8781713118765142343716) (lf 16980549845) (lf 16980549845))) (node (node (lf 119859250954386) (lf 963877534721294388) (lf 119859250954386) (lf 119859250954386)) (node (lf 12953526425) (lf 131954818580532) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 9445399575458545303564) (lf 6510223393) (lf 6510223393)) (lf 141304358756543)) (node (node (lf 1351717) (lf 1135033563021803622) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1008922878186094676) (lf 141300197744801) (lf 141300197744801)) (node (lf 1621353597059760168) (lf 122056528871456) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277077)) (node (node (lf 1342130966160048162) (lf 1144024266984898588) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040845519) (lf 806225706555179020) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 738671707312914452) (lf 69826438291503) (lf 69826438291503)) (lf 3162463)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 59926672416781) (lf 1117024659453181980) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 9933086740) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192074417) (lf 8560280123490093989908) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136348821) (lf 1135014319085289502) (lf 117110136348821) (lf 117110136348821)) (node (lf 7852171301) (lf 1026930677746794540) (lf 7852171301) (lf 7852171301)) (node (lf 139103322218653) (lf 1071955129416925232) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 129749620490308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 954870336271843392) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362510381) (lf 8412670162993851039802) (lf 4362510381) (lf 4362510381)) (node (lf 59930430971941) (lf 8560081960708442816524) (lf 59930430971941) (lf 59930430971941)) (lf 70926620958785)) (node (node (lf 1026915284316102818) (lf 9150593950447406153752) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 1144052857240010876) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 127555160834096) (lf 132506789159081) (lf 132506789159081)) (lf 3440943))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 8486276985408123666472) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553853078) (lf 16577511494) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 8781541979780278698016) (lf 2007267) (lf 2007267))) (node (node (lf 14429642899) (lf 878297596391964716) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 1135039059036438572) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 999920075568562268) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 8781650087062056714310) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214846493) (lf 138551888470140) (lf 2214846493) (lf 2214846493)) (node (lf 4362592315) (lf 9298185936127558189114) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 8781641047976964751372) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751809)) (node (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 9298167937122211463254) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 129755660517446) (lf 1941613) (lf 1941613)) (lf 3178821))) (node (node (node (lf 1206988891270258692) (lf 954870333587488792) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35737416605737) (lf 8265096200508301541416) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 16577839214) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8707655926492527198244) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278484) (lf 109964250431534) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639449) (lf 1135039059170656302) (lf 3825639449) (lf 3825639449)) (node (lf 8657838175) (lf 140746884644876) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609606975724) (lf 9445777921807710224476) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454621) (lf 1035951072684589152) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 9371909865326282195008) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 120956211920916) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 101716705222821) (lf 8264979100320919928860) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738445) (lf 1135039062794535012) (lf 14832738445) (lf 14832738445)) (node (lf 132507057627309) (lf 130856782774366) (lf 132507057627309) (lf 132507057627309)) (lf 3260753))) (node (node (node (lf 1728659) (lf 1008913529384468508) (lf 1728659) (lf 1728659)) (node (lf 1080961229026328744) (lf 7084360466799689891884) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725718605853) (lf 98417297096740) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443416757) (lf 8191246178216592326704) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214830101) (lf 131954483036212) (lf 2214830101) (lf 2214830101)) (node (lf 16711622809) (lf 1080980470881746996) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 8117288045344570212364) (lf 141302345490593) (lf 141302345490593)) (lf 140203773386943)) (node (node (lf 55528894341157) (lf 139654083887171) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 1135023667752697940) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 140748226822176) (lf 136904835916005) (lf 136904835916005)) (lf 3227941)) (node (node (lf 1417261) (lf 9150539909450900865052) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1112485874379390988) (lf 1728595) (lf 1728595)) (node (lf 140203907735783) (lf 8707601874500905631764) (lf 140203907735783) (lf 140203907735783)) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 9372080982320913285148) (lf 7315234829) (lf 7315234829)) (node (lf 134154714497172) (lf 10738393120) (lf 134154714497172) (lf 134154714497172)) (node (lf 141303419347121) (lf 6493992592248802672672) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 954862087519248530) (lf 878304193193394216) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 828761849185206420) (lf 9298113870836938735660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9298167940976811344028) (lf 127555362160708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056315) (lf 1062970465587003460) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 8389140525) (lf 9298113878533520130106) (lf 8389140525) (lf 8389140525)) (node (lf 64328208785445) (lf 990868890010025996) (lf 64328208785445) (lf 64328208785445)) (lf 141304359002361)) (node (node (lf 1368103) (lf 9150296715071022415900) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1080987070099095636) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052578913616040) (lf 13288128580) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 104465417232550) (lf 7822257249148155150376) (lf 104465417232550) (lf 104465417232550)) (node (lf 5839167513) (lf 2023504) (lf 5839167513) (lf 5839167513)) (node (lf 2023635) (lf 1153009474127659040) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 109964250415148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 9372080991117006307372) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 81373255860236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658067565) (lf 1062970465587003472) (lf 8658067565) (lf 8658067565))) (node (node (lf 4362346525) (lf 1026937276360065108) (lf 4362346525) (lf 4362346525)) (node (lf 4228341807) (lf 1135039059975962682) (lf 4228341807) (lf 4228341807)) (node (lf 1099008066820260004) (lf 9445732841830971326476) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141303956250849)) (node (node (lf 57727649128485) (lf 8486276978811053899804) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695949) (lf 1080989269927690336) (lf 1695949) (lf 1695949)) (node (lf 1639370194860933164) (lf 14898937936) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3293509))) (node (node (node (lf 112161730035853) (lf 1116999920173121560) (lf 112161730035853) (lf 112161730035853)) (node (lf 97318524526761) (lf 9298167911833444024360) (lf 97318524526761) (lf 97318524526761)) (node (lf 12765696389844770185298) (lf 806241100255068180) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 7852564565) (lf 1071946878650187812) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550643859) (lf 131954482987054) (lf 12550643859) (lf 12550643859)) (node (lf 3825541145) (lf 8264979113515059462196) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 666609715228344332) (lf 70925010329633) (lf 70925010329633)) (lf 1153060609204256988)) (node (node (lf 1008911880453079196) (lf 1144037463741677664) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 130851816718356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301)) (node (node (lf 15637749925) (lf 1080969474154692636) (lf 15637749925) (lf 15637749925)) (node (lf 5436465223) (lf 1135043461646352504) (lf 5436465223) (lf 5436465223)) (node (lf 139104127393965) (lf 130857722298476) (lf 139104127393965) (lf 139104127393965)) (lf 3227993))) (node (node (node (lf 46732801187861) (lf 1116999920441557020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 999897534573559844) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 1062946276331094064) (lf 974951) (lf 974951))) (node (node (lf 6241394717) (lf 878307492936286266) (lf 6241394717) (lf 6241394717)) (node (lf 16845889723) (lf 9298185932829023305780) (lf 16845889723) (lf 16845889723)) (node (lf 1153045214564941984) (lf 738667309266403340) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881518900173848766)) (node (node (lf 88255274414894044227608580) (lf 1144052856904466556) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231053472) (lf 1144031966519083094) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404873) (lf 11006509092) (lf 132506789404873) (lf 132506789404873)) (lf 3408169)) (node (node (lf 7315267629) (lf 9150548916650155622428) (lf 7315267629) (lf 7315267629)) (node (lf 14698586323) (lf 135799081926668) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 8707655917696434176020) (lf 140203773452463) (lf 140203773452463)) (lf 3408231)))) (node (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 1144024267119116318) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151175) (lf 11811577904) (lf 5839151175) (lf 5839151175)) (node (lf 1085498367919587504) (lf 792721499911225376) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 5838675991) (lf 5838675991)) (node (lf 1098977826827436180) (lf 9150593961442522431532) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826911) (lf 108863664291910) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 1153043558988234820) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819112095) (lf 1144021520621748288) (lf 12819112095) (lf 12819112095)) (node (lf 8389042205) (lf 8412724206189379584058) (lf 8389042205) (lf 8389042205)) (node (lf 107598678076773038304034852) (lf 1071933684510654476) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304358969585)) (node (node (lf 11342766243) (lf 7822176177757792567324) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 9298185950421209350228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 15570108484) (lf 909419) (lf 909419)) (lf 3522871))) (node (node (node (lf 13490266265) (lf 3441023) (lf 13490266265) (lf 13490266265)) (node (lf 1071961176731410598) (lf 9150422822457658785832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120967253) (lf 16577691740) (lf 8120967253) (lf 8120967253)) (node (lf 1859795) (lf 8781650066171335786528) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 1026927928967725100) (lf 3825410069) (lf 3825410069)) (node (lf 1564823) (lf 954873083842953262) (lf 1564823) (lf 1564823)) (node (lf 9371954918370892693662) (lf 9395798028) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 1062971565098647632) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88521357631641) (lf 1144030866671910996) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 1135017070146060352) (lf 8523341871) (lf 8523341871)) (node (lf 61029808365639) (lf 8781713105571002810380) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171700960)) (node (node (lf 10920940896786378440740) (lf 9150368772665060474908) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695939) (lf 1117024664016584800) (lf 1695939) (lf 1695939)) (node (lf 132507057873125) (lf 17180917840) (lf 132507057873125) (lf 132507057873125)) (lf 3227975))) (node (node (node (lf 5436219405) (lf 878294296783290396) (lf 5436219405) (lf 5436219405)) (node (lf 132503030849705) (lf 1117024660258488360) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810651) (lf 999897533499818004) (lf 1810651) (lf 1810651)) (node (lf 16712114405) (lf 1062939679261327396) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373279) (lf 878304193998700596) (lf 14698373279) (lf 14698373279)) (node (lf 12416622761) (lf 1080969475765305396) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 8191020978444014092300) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711704186634616894)) (node (node (lf 303139) (lf 1135032463510175844) (lf 303139) (lf 303139)) (node (lf 70922862469153) (lf 1135039060378615872) (lf 70922862469153) (lf 70922862469153)) (node (lf 57731273498665) (lf 10737975328) (lf 57731273498665) (lf 57731273498665)) (lf 3375377)) (node (node (lf 15637881001) (lf 954873082634993692) (lf 15637881001) (lf 15637881001)) (node (lf 7449731143) (lf 9395658764) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368015970476) (lf 720657308803399700) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244381))) (node (node (node (lf 83418980840614172431630340) (lf 878296495940796446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 417811) (lf 9150422824656682041388) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 135801497747504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023655) (lf 8781641067768174051376) (lf 2023655) (lf 2023655))) (node (node (lf 6241361933) (lf 1008913531397734458) (lf 6241361933) (lf 6241361933)) (node (lf 4362559517) (lf 8265006138411358617658) (lf 4362559517) (lf 4362559517)) (node (lf 15504023779) (lf 8191093036038052151308) (lf 15504023779) (lf 15504023779)) (lf 70927023841377)) (node (node (lf 99517413499043) (lf 1117002668952191000) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 131956697792612) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 129753378816036) (lf 136905372803301) (lf 136905372803301)) (lf 3522857)) (node (node (lf 368653) (lf 9150593952646429409308) (lf 368653) (lf 368653)) (node (lf 8043744303020015894674) (lf 1112511163147206668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 1044916484390289428) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p32885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63a817c013031940b61f583d71ac538160778f2f1c0940ae35280e6a053016c6935027a0360fac1eb90259986016c6b1502389ba11ea810c7dd0f95201640288330f95407e15f8370a03b19c43225019834208e27d0c6811f413ab634080b308591d9641287649d4f20c43d743eb87d63ab480c8ea720370f3c0858052a0330fac80c8ead1fc6406a7dcc4591f71406e0308d609f3f1a047cf4eab8b5a16ac3224ea79d561aec75350199b5e1aec6d45017820a126280acfd105921a2c3a34ead9b4e017c6604ea99d5e3ab41f08ea89d5f0f6c1ec8eae9fb313bc7ec50138dde12f2808c0cd03aa0122807c65d0da9403635282f8a0170e1432243eb87d6369a7ffc1031ffd40261738370a00f132423e500585ca0dca801cf1d1005400606582c89fff014c1dd80e29ffb031c0214ffb90261e823aec7a70eb90fae1ec83eb1b5601840908d609ff3183437086008fbb20cc3ee43eb87b607cc1ec83d5075e0fac6d88daf1b5636cc7f886e30b7236a440488130fc23fe46b084ef08ca12f27fcc3ad09c23faa7fbc8091feb3c4c23e4ff388b212f27f8c4590dc613ac25e43eb8df60f641ed83d5075e0eb46d785b91012204c3f083eb00be01846b08db11b5633047f78da908fa03f40758d4b00a60eec79d4fef89da0f3c0888459097a125424c86e91fdb199c3674feb81ee11f27f4c0691e8d3f9e0348fe588ca038a7f1c3cf0222014a7f0c20d0b713f7e340867d09813f76340867d096d399e28685111ccd159e2b3838a9fb718443004fd98dc612f27ebc4d919893f562dc8fd3897e1f8a7e8c36706da0b227e7c3b91f9b0a1c142801c9dd33ba42dc4fcb89b2139c71c4fc989b234a27e3cfc71f92133426c8ecc9f933f1c75d84c51d853f1e26784e509b63aca7e2c1df0196011a7e1c19b0a8112fe3f5880a897712fc1e084ba9f8302bc2154f638cfa0d3c7b146f58cfa1bd27dfc6a50d9d0a66141829b053205fc034801c9f7b0a0404482e105353eee2888f0c9f7313b424c47c78f8e0ed27dbc7b10f951f4e3ae87a70fa51a4633d8690883719ec20d4fb586920dca7d9c6851b1d3ec633d858b1e591a5633d86949f5f0b940204fad90662012782c67b1e093eae1778f049f4b16347d24fa986921c9c1bc4839907620e27d3ccbd00ba36227d2c67b05da1a3a7d1c14f06ed1ec641987b08837164420d4fa181663e7e1fa842c9f3b1d743d387b89f370d4411b4f998af23e5e0d285549f270d147c94f958a4219127afc67b05da3d7a7c9c1a104ba08da7c8c67b0b0e1a3a7c7c67b1ebd3e3633285c50d993e2e33d82ed0cba16343474f898c761b427c3c3530bfd3db63328f6c9f0b0b941a4826906e53bd604684948f2b0aac77a87748e9f1d3c3ca4f838cfa1a843784f8185020b74334829a90333dd40e0477b90321dea7bfc23705620dca7bec19104413dee2e686d29ef31ea4414c82b10510a7e140829e9eef1a843674f758ef620644164f7385020b7414d4f718b9a089a7b7c5cd0d9d3db62e286ce9ed719a43684f698cd23d623d5c74f0f551fee40c87fa9ecf19ec32f8f6505621a3a40dc67b0cc60b8c34747518ea2206c3144f6589fe15527b1c6ab0de91e5e3a8879705553d863d4877990561de23fac83b0fe93d7e32e868e9ebb18f41644f5b8d4219127acc6a10da13d5e141867d0d5619127aac28105310a76140829c9ea707ec0fe8d109ea3393c1018cf49e9f1fd441d87749e9b080c2ce85b8847b1a84379423b84760af411e4f4b821e056a03fc1610361002e005800700021024146838900fe3d263da876790261d9a7a3c45f01c53d1608f811d01ce1b5e14182f90c6a0b2214bc281052d1b4e36b862d0da53d0e34080ab07ea10aa7a0c67b0cbe261a79fc6670da9262633d89888a7319fc0d485050aa514ce299862f0a710dee20284091a9d0dde1bd82af06ed3cf65ae8bd70e022f6279dc06901c53ce639483490de93cde086805290030dac1b282c88acf1edc2b3874d8e9a200279ac21f07a20152799c8070f6720943d94f31857a0dca797c3cf0226014a796c2e90d291f563d888330fa91e3e11882ab0f1e20ac3cd43a187020e82795c67b08370bb434a4413882618c420d4f298c5a18ec2084f27843201524c7c287015a3b7a4c6c1a50aad261e1768692930b26144c3898d0866263a792c08d082d3c8e177869493130bbc34949859306262421a8984930710e421f89829e43197c3464f1f816612d41aa842b0c761bd278ec8310f013c6e1be87530f5e0e24200804f01d6126a78cc50d0b6d3c5e16e83749e2b1d64789c8130fc13c461be851500520e2a3c4c74d0f113c3e06380909e1b00a41be838b02ea3c2e3db87718fd61dc23c1c8330f053c2623283ca9e0f167c11781e69e0b19743484f03805206dc28881729e03004c0ee80449dff0bac0f04efd85ce0de277dc83710391eee41887ba9df3004c0224ef78b3a16da3c8c2ab0f223bd641d87969de70d141204ef183a20112777c78110621d4a776c1d700893b8e1aa86a11dc53bae06282c89dd3202c3f5875a9dcf1d5c3b7c8250edd3b9628785b69dc719f4259871b0de93b861f386029dbf19fc0d282c89dbb05f400e4edb85ce052c06745f78cfa17dc5eac1ad0ab1297e5ea855f14bd3b660d285529daf02ac215454189fa150276ac1790039) (ReplayFast.packedGroup 6 0xffa0c1c183003943de2cf81e6a01b0f7c80650f5869e1aac17c50f381964122878c013032143be300856d0c09438e1c090e280f7102403d49838212260a876c037059101ee05e807aa1d7166c2db406580ca03a2874c3cd0d96103c24d50e78b4a3c2241bc3e5106d43961e8821f00b1438e2d2905aa1c307ec02750bf8cc642fa86fc42121a5437617281e0a1b7011486cc013218d435e048866f012543562788498a1a70f7c29e8390a1a33e741c550cf8b5243362d38644a197024404990c98cde3d52863c18d031e14b414d50c588420e4a861c6690bc1430676086450b520f2a85fc2e30d2142f600b818ea177119c32250b9879a17647f3c6cb0d863b047f38644a16f0d2c3f650a38b4a086c85148118bd2203c40887830f7e3c1c0048394a16b20d402050b38a220e2a858c40b07113c9610d8f24a15f0d3c35586f89f2b149c7ca50ad89fe154a855c7170da142a61db83c30bb9429e1fa842aa14b1694851c60b0bb9428630a8534a13f169430385dc9e4b182c0e8826f209609d411984271e493bae228847a884f033477540b7884e02da841c451210542761c487bb0f5d426e3dd8394a133185429485dca12f199c368509584320142849c1d7008141e60139078a1231b8c25b40ad815a02c400e508f823e039c17c87ed0c7618b4846c4170935422e08883cf00ad422635a85bca10f0044021508582be079a841c4c508f53c261f38f08a10300cc00e507f8d6a16e283ec79b10051f1e3e381e6a0f7412402050798b6e3ccc83147c78f161f1a83bc22904e9148e0b18522a0eb1ffc3fb507382023cea838c1dd04e541be2028388a0db058400e506b86de1844139506981f6007c02750678202260a832c54f00fd20c62328830a0c7102c1c6504d8dc61d0a809c0c51069403629e83949ff3074413a4ff183a201027ecc36320993f0e06380409d5f20d47574f25a09a0102064c0c101920b22757c2c9046609ca754c3e5073d148e29185458a8a141a4c1c0690125210e2a481b0907707bc13a48378a8e0e8241ac1cb03b20b222b3c37d0acd20ce2d68ff890630f9c7ec482b87ce404a412c6771f85208e0f88f52904319bc792481f888a260a2a0c6770a81150e33b854287130df41c4438d86fa0e321c3c37d070d0e2e1be838a8d0f19cc34346df8cea1b7a36ec6750db90e461bf8390872b0dfc1ca481d8aba2e1a148c27905210e4e1bf83928fdb0a0c80647c19d520f5c75747ad87ce3fc23bfc7ad0efd1e9e41587c08e9720ac3a547a58f4e1e923c5c7a70f151dce3d387728f3b20cc3ce44578fda115a3b1c7ed0ec51ffe41b881c8fe320dc41a47eb906e1fc23c6c83b0f191dae41d876a8fcf1fac42147a38fd61e8a007c825001d1f6641287fe8faf20943eb47bf904a1efa3cdc8310f351d2641887488f8b20c43f34629904618a23e1c8210c511f0640f862888af1f6422b43b58f8a0ed23cec7c307691e6e3e083b485571e74155474b8f360aaa007c74b001d1d263a4800e9f5719ec7d54fb18e723ec27cbc67f1f2d3e6633f8f989f830fec7e0423d8cfa08f27c8c2ed1f213d9e2b78f669ecb19fc7b24f858e4e3e1279cc67d1e713c7e33e8f1e9e4319ec7904f2d8cf63cb24c3c67b130d263633f898c874b0e041d246f18cfa1bc237cc67d0df11bce33e86f287ff0e0c1ff46938cf61a4a347c67b0d1d1a3633d868c8def19f437b429b85020a6a2aac67f0aa92f5633f8bd48ab319fc2ac45518cfe154276cc67f1db1154e33f85528aaf19fc2ab43a387020e8a1cfc381073d141e1c2850682cb0a140b24ed78d023b5a214c681085110c6340843088571a04215442f8d0210ba7c5c72b1f153d062c38f40a0c31a142b5505f8592032482ec2930121416e1f283ca9d831174760505983b2072c82bc11f023a0b2282ac0cd03b20102829c421076a0e4c3e188330f7941461db83c1092920563f58814a09f1b6c2f55047818e411a826c369209300bc824504b86c608d4139504980620b22823d0430125411629e8564a08700440205041871640fe79985b6a07b07740244efb8d7611f23ccc2ab0c523bec3cc503b8cca1b5281cc37105ba0b9c048503785be0242760c45b0c893aa675483dd07be3b02813c2e705ba0252807c1df05911e7e15587ad0f3d3fde3a1900f0e893fbe34487468eab20cc3aa4fe787060f2a409c913123e1c0c48d43ab804e0eb41d5840b08fe0e243f0c7e110261ed2791c6a90de93a9e35d85b88f033a9c3c0480b875e0eb435d8ff68f4319ec79143eb81d20be614182f887ab409c1f583dd07ae36dc09083eb07be0f5c6de83dd1b6e409c1ea87a101d6202c6618fef1b6a03f47f38d4c901703ac07c80ff1a9a3fa46da47a187d60f5c6dd820d07be36f41ee8db7204e0f541d7880b19863fbc6da86bb0b72202440987a1020611940728fd905e636fc1ad83269fdf3fc47f7480b841a090c1d783ad206e36d435d85b91012202c40987eb0fc21d6c23e804f0986007c6a680c70202055281bc3d5075e13b422c8ff1202636fc35b85b910161fac3ad804f003e40d40878d4c885b1a0421647f990561fe281ac15702aa0b9c1b9503387ea1912816c2e700813fde7fb85b8903b2074314502787d60f5c6dd902707d60f5c1d783ad041a40b46da86bb01ee16e440488130fc2137423e50318026)) (q (ReplayFast.packedGroup 6 0xe2a92ec0e524b703a40348114a4b30fd42144603828a47222fec603078617f202cc3d100b1495e03480e0a0db0e0401b906ca18b0f7486245f58bea17e41e552558cde02347a452538c96158c928c2d90d0d493e1a88240a49b179436e5229867648a2925c5cd0451178e33085e2a493481c31152478b1a3caa922c2dd248719a47aa52418e5e0ba4782523f891e13ea91ec089019d33ce0fe8cf2a47707440c75239891e1b4a91bc3530ded48d638092338d321b7a918c227032548be1a58600a45b19747ac519ba3360102773cee702e948ae34f86de94db182c53652298d3e129c36f52238cc6488a913c34706e94896171829aa4470b8c349522185c6198c7aa521f9ff61d627ddc1fb1f754876337808f1ee5486e0a68492a43307fc027521782be3c3290ac6690535484e2ce8ee8a4230e041c191c6a41f0ba43918fb4a41b19844c446e78dce049425e520b883648263d08040a40f010c2c78040a40b057c783520382be07aa900c3c70c0947fe1708296a3fb13641f651fb89ce0fb28fcc5810a6547de1e3801ca27b44f41f651f583fe347240bc06920e6119c7a390d70822024a2f4c5e90f171e2c40b51f380660e828f8c4ff0aa147be0818050a3db047c0a951eb80da047407151e985be0a5a8f3c1c702c206328f2c067018602528f1c52d0a4a191274ec3db07b23a728a9c3bb22a5478635d859b1dd1477e1ed91dda1623edc8ab479f84f60ce43cf51db8336150e27e8542a13f14a41e8821f213d3bee07b84cb08a23bea8ecc8050b6d475e0118388a3ab0ebc10a85b6a3a70e243f0847884730d1411c51d18a52176a8e7c7df0f660e1a896d12d03d543b601a90eca39b005c04a51cb8692472282dc38120b51e6627e8798a3930b9c1ba51c7815610b28e2c0e701c60d3417c51c3812a470600b8190a2bf43c4020512ba256010289bc4890cce1b327f7c4b306aa1bda53cca791ae635f42868d7e94f329e428885151ba129e66d0850f1b3d26c62169137085526be215881e86370c5418d830915a526b64d78a6f135a0bec4d84a6f935e0bfc1828a6e94db086c8af49af935e29b41888a7895031b1c7f74a77a3822a2453b82fb150147068e08a79060e29ba8e0c301062629b28dfc19d0f1d02a605480a5003946f65f2805f186d46ee8d88c20a37314542878d1a82ef06dc1468176a36f0a346a451b58a1a0e2a8d9c60922bd46c65f0805f186546be1c591ad9e1605da8d5c77123531d6c0274d018a423b025bdc0af00392dd66658b739b22017c6dd497f84160844727497d9a02145469c497b92f62dcc4be843912fd2dce21e843b16f525ee5b9897b088a2dd2584c31f060a2c228d3c3d9099a0fb288ac02707112eb61e483bb0c1217625ccc64f22292e562b08a0a972319fc33e85fa930b14342878c6e903f261440f8b91087610dc5cc4b91972a11045d6481f8886207c21e8b909497292c5bf8563170d46962cd83db0f353f6e3718fda893b11441ec879c892f125c1dd849ca34702c40538042a3433c4c240519f81ce4554071519d8f8a1eba774cee9009d466e0928123106946660828f46a32f119409084b8a3233c4c8c851958d7611fa8c9c3d1231d46462039082a31f040c02947e58fc211fa3d2c7a50fc91f3e78987cf07d946363a9804ea3170e2423dc7e108f546261f69187a23e1f2a8c2c11d2169460e063836306d2432c82480672169423e84780e2a3030ea4024517f8b3a07aa8becfb7071145ee1698f60a21b0f4488651798336157c0df5177831a063c2bf881aa2eb1bdc37882af130f18b434845e38b22261a2edc5db077a178a79cc4ad1e7145ce23280e4a2e300747e681a705913d860e08f6106c10cfe19f86dca2df15742a04837874e00cc41b516d879e044424a516b8e8a1d0c32e8986a2d3053c1ba51678d321b728b2c71906a617cc11e51638c5a18c4256842b057e1bd28b0c6691f79457e2d285dea2bb1a8437a500788a2401a8adc45907ce0f2a8acc4c707d93b863718ee0a2af137c1f647938ef61e4a887d10f1e7545561a687eca2a70f242ee5151820a117c24a514f89d642428a6c465020e3cea848c3e721210ed61da914b9e2611e28a4c10102423cea866c67b0b251a8e2f185dd0d4643328a3c1d3043609d28a0c1052281451636484f1228712641e485d8a28304840ab513f86de09d289ec79b0f9144ee0fe859d0a1e16dc0b987738ee6203289cc7ed01d105ce0af8172a26f0f8c1d0504186fa410289ac465025544ce2d28600a24319b4890513183aa071c76a80670591444e0149112a25f3c2c0b9510583ee4412811d0230fc20e22896c3370f1d44ae0088094a0fb16740fb907d0b6d44a601485150719449e2ce879aa24b3ca417c5123820e014a890c18b1ea9447e2ce879ca23b16740fb81e6a23716740f3511983ae064288bc40b21621f84775511585a21a1a889d0b31e163c0a820c50d20811e063c0838a80f7009c03d51118d560d3c379510f869a039a858c0272161443610e8054a2173c4c1da5023880a408a884c51521d51f56059842e88930e243ea8448a01f073480751078c2e177a882c59d1e31440e1f0879a9e930b8414d407b881201ec7a48388a1a343440275101881a433a1fdc3fb08593bae2658eeaa1ff042487ec06901cd43ee1e580e70d5a0be287cc06b084a) (ReplayFast.packedGroup 6 0x4d367e083a4a69703349585349834207829a3c34506e54b8e20292e307114d163e691a6a6870e2c9a0cf330b754cfe35d8478a67b166c1ef879aa677166c1ef879ca6731cf41bb5337801245fa99ac3490ded4cce3d2832a8f87041c028445788ae1f0a998c22d0bf94cbe2108448a65b42c420580f1234346843da532b8a9e0e92994c1630a0d4c9e7998fe18b3a3f82992c40123854c8e2cd85b8a6430ecc3d887dd0b630e1c2d88478a63f20cc3224113879e044c24d50fd820e43f23fbc7ff0fee209298ec38107514c6e1118050a0bb032c82e4087810e007298cc1610321112605e8448a62f000497c53158f6e12fc88251a5a34a0fb2989c3b925e94c463db84bf0b794c3e1a38370a61b49e4788530b8dc613ac3a253098a2a4b9a983c0051e3a446a982c15d22354c0e036801ca6033dd434352ff80521454104903ea5fb0a0414281909cdf0f5c1ec8e6ea5f706148f452f98f764312224c02708121122758c3db07ae3ac297bc3cf25eb088c02a52f38772015293bc281050a18cc320852f0321019e0618067012541d693b842108aa195e1c88393000200b41c583890a82195c2019074a5e307540e382c8a3f71ecc3e691faa5df029c16452ed8f764032975cf110f6e1e24974c59d03fa421288ec50d0b3a07dc88e8005207d3aae7558604a5af3c4428a92d70f6d4b9e2cd903ea5cb4454971cfb7234d4476882900322394b862008386a5bf1f2c3d89114a5bb16741008f18a5b70f6426a83eca5b3005c0c652d7897e3bda96ac20d1d4d4b4e35b85b89def07dc77b52d181d645ca967c59d02e61dcc2dd510b801a020277dd10b1df54b36053806d1e8d4b0e104859d25854b2e93187db1df546968d287c8a59301b407452c3a5864ae2963c45f09354b162a4807ea57708bc0fb92baa587400c84252c1897e16ea7eacefb0d763f52775c0f11dd54afe034810701253bae2058eeaa57b117c07252bb854e400c8844ffb88ca3fea95cc515041216da87fc45f21fd4ace0ca8f8104e94a8e0e7829303294a8607980ff1c6149ee78a804ea2070eec1e485dea1ef03fc07c8de088f711ec85850c187b63e7627283ec9ec303e4721c4091c83013c7ce838883b70da40ed827498bb10142048c5c9c7f42c47ce90689c5f0f6c1eb8e2e9c77390c2698e3e9837131c26f8e40981714445eec15f225d1e3671d80fb1bc51d2633f83a486470ea402242a782be43da152c3cd21810a861db92a284ff0f6c1f6427d88a2167c88142778c2a4742118c2870506039a0f6c4d509d23b32007cc3100be30c40078c1f0436306c0f782a7054a09ec13e802300ba304c0f68c39079a09dc027875b0ee21e2495981e525421dd43c6823084ef2f7413f827704fa008c1be80eb01f2302c22f8fe900d249fc08f80e700561fb43a48f1a83db0a8415382a504f609e401180ff009e07b43ad87710f4649ec19483230d723d8295bc6130bb14ad607f804ea5670a8415381ed038249ea007cc31001e017c60f521f809e487c19152b183aa010285dc46921754abe1dd929b87921782944c11f20da417a226c685089946ae00d818ca19b13cc0ab4ffb80d203a27ddc3b707861782628c3430fd9312e3368f54988318b431c85348f0f1a0405982c8864b19fc866400f801e30c20f6c023042246ac944400f84fe09f4011837d00ba304c1928c4b0b3e07b46208fbb18364a6c0ff87850f12003c3ad802b009e3fc407c80c7181507b62cf83db04f609f430a81dd04de09d4116836f03da31443c484e50fa20fb2192c05d18262f7413b860b1e4a306c0fd83251f763102192c27b04fa09e40ee826f04ea08b41ab81e51e1a1e1c2848ffb0bb61ac419252ad89a60fb2827c3e1209d4aae8e48274a3531e248d452a98cca14d27ddc27d04f23eea953c67b103d44562049114a3c3029c067512f805244ba40bc101102d29be10b91e082ef00940bb431b863629ba8a2c3cd22894a561ed9156a46b086c94a46e789de1b9a8a3c615228d45a616e9168816f00a48594035806a02da84cc21b2131418e01390628c070d1c301522b866a48d219dc33b2455476e2af91da9063048441848258abe209281fd03f07154a963968faa8b5702ac7cf45238b56148a7e0c6811f813e4632f8f90a5470f0c2ef52a184f609f494fc59f03d54a767db838aa53300cc94c5295879a077430a8529032a428c0c7816102c6176c364929d00264a5294ec3a70ab242fc2c95295a52a011a94dc27b04fa07fc0f55299874e011280bc45f202d4a5e0a39198a52b3eac2cb52938c621a42948c467082112ae22884aaa51f07ec3e3528d88024a0a945c40523ad4a26011827d04f214441088174a50f19b429752859ffa031c08090131fb247b2941c0c720cd3e1e7c385faa503047c1b1815689ff13fc2b98ed8a4ff01a40738f3b069a031c8f590b4a4fb008c1c54fe982123fa293dc27d04f200840b851098412442293ccfb707d9445e0789116a02749e40219013008949e6018802f084e20d4024527789a210841ee84aaa4eb031c7f852738a52063a938c2ef0d21159e29e85669e073c0c3b78784a4df1014841526d810a0072935c4850795107620e844aa4d3114423e52678796402e1c1900aa4cb1984346526386fe11441ee879aa4c317fc2fe83550b5a497e25986f4a29311948a4512fa25e))) (q (q (ReplayFast.packedGroup 6 0x469c6b78d6727ce013c77487530eae1acc99e87b30712100c22b53e788b218641788c151832080c97581dd01d601a407380e321ea04a409387ed260a4e4c39f836b10020ee42bd904922e201fa99dc02314de35942cd837d0eaa3eb43d8933b009e4ec42dc8389089e03ac6b786b10802019c24b806901ce038c275938b869a04aa975d2eb0406008c9c593e725d54fa611993e8a6eb0a1c9ba52eb8406077417885af00964fb46ad82290c1e4bac13745958cfe19ec2ca53ef80464e346b453ed8046356c9848d6ca7d70a04142818ca7d308d416453e780ba35da9bcc26f26f2063a9f2c28906514f8e07393e180de19129efcf050d22198424d41e981fe35947f490ff05e60d3487a82f903d21ab41168600a58f3fa487f9155258d4dae140936aa7bb20e436f53db8e5a42fa9ecc6b706ba0caa9ebc1d106454f561b7861920e1463613e80ff23194f4e28a9342a7a34b7c86053cf8d6a4c8a7a4c81b03213d1e3da8767010537563368f488b33074c94c43a380660e8a178c02304064e341018f470b320bc40118dd51aa616748e153cd8172020a7a3c20300464e34080859904060bc46ea859d0d6e008c7a68ee9100e03fc3d98dc300d243fc7a38389023e10043f68093028e4dea9e5cfd91fe14f2607f8e0ea4ff117c94293ad24fd4f1e0198040a78b14542868d7ca087031c0ad836904c6410c86553c38b6e0ebc1f653c181f203fc7084479876611e29dfd3111bd14ef62cd91c2a77742fc0c853b9821e411a9cdc0c720794c4628a93111e21470e35b80f91dd13d8614990ec8b33080c2cc81dd05e24a640118f611ab235346a586b709ca0f5c1f690678f963eb47a64599840607740638041002a004494c85af0096166483391c30c1e4e6608780910126432c15782dd02b613b4241848707d243ea8e1c0c703ba0104008810f219608a40ed50678b32077494c80c7008200ac011932507123c442028d788b3307740638041005600540089299207a008c8e1860f0b0240c41339399021e3d2c04984c309da120c243840107d21f041c483cb0f6616643e683ed20cd4e660119399264a0e228e1c1dd018e0104018801125324e6c8e153b787ae0fb29cdc0c7021e0244149845f1e8a3fa23e9c7d307d9470e015802323864c963d787b90f761d7402780ff1b5245248628dc0a387031c0ee802307160e249928509080a0a0419291c31fb24e6a969c0f901fe353a944c6b7268541ce22f91eb021e117c83980692511419e1788dbf20ce1edc25f92d2a0cf008c1c4840120cd4ed63d987cd21814ece86087cb1f5a4ec635b9322a75f19ec33e8744a41b3f3421342f184060bc490653a58a1a4b9a178c023271a184417880231ba629bc178836f1b8613c47a58d5301f20bc41b78dc309e23d2c6a98e438046390a906c203241a008c2d782f114f20e2c3db87890ee24b9c9c68d7d274a374a906c36f03a209cc1168ff903de008c906838b0f6e1ee43c4875d009e16740f4830d268548361b78ff903de0bc4011850d0b3a4ebc6e98a6f1b8613c47a581051aa6056c07c920d0d623ba29d7c36f188a310c0e88273209608cc80984271fe24eb601983a8a0cb08cc83252b580464ad41c5520d892e48343a353ab884212aa9d4c3d7274f136493c928a85e30bc41b7861903ba16bc0259076a74b16748428173045a06cc83553a1a17603a29cec3b709714c163f690f50e8520ee011939c85e3074c30c836f10760bc49d084f10c320dbc54081d3004641c47a5822d274a0abc1a8829b02ae03ac027875b0eae1e243d9838b0a124c140c853a586de18642788f4b20e22a040e98241058a0ae4158816120260a6c0c885090b0a1d1c35893a38b3a4d0a9d0c2f109e2074c30c836f004609cc82582331ec23d2c6068c11084e04140ad4f4b818e3d2a9cfc42720f50bc60e9861906de20ec30c836f05e24e6e84e939a94df03fc537509d804642729cec389256b1ee43ae92b4a737008c6e390710b3608b49cc83890f6e1ee425f87890eba3d340f4830d009d4e66200928306f50bc601182f1213b03fc02787570f6641ba178c36f03a61864139823304ea412c0118c3b187e20dc2138da9008241ec015868b05e220c40c58dc12386427486251c3880230ec1bd904b018e470c149907aa72f36f42cd81e9222a0bcc87f8d4ca72b43146bd53938046124c24c840101d639029c8c4051bc14b1e08492c6a71f02dc7db827e951b1084546532580460e2c8eb850926494e362ce9040a7173c443dc875d01e6013a9c4c0231ec14e1e07c804e810f124c24b83b9010d41d61ee9074a70b0ef43005269899649a29c1c2f321fd4e062768ff2a6ff166c78c537d820a4af28cac40b08a246529bdc10f092d4de61169304a6ef0e140b1801ca6eb0a0404a537398e231cc807537188be03a29b7c00707294db63328536a6d70b74164536982c2058c2ac536789da116441553658b3642c479992d4a6b73c4428a821326b54626263845123114bae11692eaa3130df48c45363900a0fb29b0c427201e010298dc10d26354d7e10686bb0b794d76788851504124d6e35d93108133061404c5359845e167c0af87c697bb14440f88bdca643101426c837d234e1f2c990849ca2b30f648ac53578e3a08f29aac4d926a749e48585351a4aa0a6c3348496a69f251449c843512d5) (ReplayFast.packedGroup 6 0x1ecc1c487c5080a37123e2c07f001e156c01181ff181e1d5c3d9838b14f207441c484011b7601746b593b90f89303e6dd8c49188e013c02e80eb01f203fc6b58d5524fe37123e2d3891aa9168e08790728b4344d4073444d89ca11322ccc22d05e60792241c1d1206206547f88289279907160e781c50591003e0078483264a354a2a2c1fb1c7d0a3e10d92b2801f120c0078023051e44543dc875d03fe1f12147c0231a9e101496983890f721d7490c400f89064cc401185450a120e2c3dc875d0f6e1e243b8800f03fe4e1a007c5270a4214241e6923503ba18540078023048630346078c1103fe3514760804f01d605cc0af8175060a0b3414781eb03ca16842d1822d033209bc0e085d30eea126c3a883ef082d15162a293251a9a01746a14545a64a18541e681dd0b32450c2789395214a04142788d590c2a16646a683cd004615142ec83c90b4a126c6ab840122fa43022a2c615079a303419286cb0d86170c242900b1e360f2c00b806f0a8a0fa29cacd591aa220dc1d38d570b2e1b6c8ba8b8aa287185408283cd22860f34365845f1e36125403784168b330f342768105250204842cc9172a2e345c40d582c88a8b151432252b38c2a074c29492b304ed09061588240a663120c03f8d55264b07fc9c452aba29213ca852c6150bb61774852827504de169c9208bd50b2509061578240a08719743684f4580d2040407345f99e8a038a241c1ff090617e48218dc3004636e402e8d6901fe013c3ab87b322574a341c45043890607fc2fc8db92086031c08792eb03a2076403490caa08701746b445f98bf2410c895909d1b6944ae02e9075a13a3592821c5f903ba4a6401180c7008200ac821850920ea0e2a821c1dd018e010401585f92532008c83a8389080210148218db4a0eb008c992504383ba185419280c7008200ac2fc92990046411c895937501d641d4027821b0ea61d5c91087bb0f66164c1c4853b080a36a41eb83948bf3077491a8615004617e48c185090a42149c1c587b70f721e243ae804f255601748218c19182a356c206864521fe0bcc35582f7186a057c2b8929f03ca4cc46b652ab81e6358a821c0eb079a017460c8c151d82126c87f8fe913061b242e9834d25550b1616282408bf30f3491a81dd2532185406393b9021e0104200840f081a004400a802b071202443db87af05021e243dd90430a424e6486585a5056a0da40ed915b054a3b0432290710ba617e4357822d05e607940af93951ae9410e08780c703ba0104008809105024ee4206840f079a48d430a832520ea433c82184890bb14de6011927b81fe49ec35c9006a3070f3487f8fe9069a1662093c12705913c6e07180e7023e166617c87ed0b521762243c0c72796460a241c1ff00fe37446dd807f26f207746248c47004601746b592750b3200ac7ec8daf213a37149dc8f4b09da120c24384891e354de6011937907121ee43d9875d0f9a013c075807f1892311c6dd939700ba35ac063918302b6130c1f64f1b9e364be46e653798802077403f8dbb00ba35ac823840526f14e5e1ed83d71bae20dc6d7538b8d7212029bcc10f1b894cf6034933b8202024299bc3a7073d4bae0638049275a0102879c0c320f543160fd8e1ca0eb01047ec82749e031afc32246378c6e1042618c615215101fe101807f004630c478080f3009e1d5c3d9838b0a1a36e2780c05d186130d602290f3009130c6101807f05e24fba3e2d2d3009d021e9f5826f04ea0d1440091c880ff021c03f82170f374e246a641e98a7600ac1ca408780ba085c03f82f12712350a03fc79b03d2080c78081dd00fe183c01182030f3607a4079804f0eae1ecc1c58509064a4bac97e83890802142c3a987c50f761d6c3d18789106e17942ad8c351862369c9bc806902123fa487f845f012e045c144817f20ea0d343f6829327b236dc824808709d636fa780c02301e6013c3ab87b3251636d2717d0bf0d22197c0c8407f83d236f410181e90f3607749759299004603cc02787570f660e2c2848da707be1d6c25f93b125fa0e243a987bb0f1230dc6df8619213a36d49cb822d04e60d941b5904920f60114061880102c201fc0c8853b0af60a547de8391086a283a3cec3490c011e6e17881e91ac5195e0ee929883d3017410192eb03ba0bc4717860f106e30646b08c1507ae16743ce87bd03d23bc4024802b006200bc065839527d20b2429d8273069217f20f4c2f1040638bc30788371ac20f5c2ce879d0f7a008c1be865707121edc3d787b90f121e6c3ae844f009e03ac0f483e700d2039c6b382f3266e431232bc2f1040638bc41b8d61213a359430792eb07ae16743ce87cb0f7a305c60985e50ab6008c1be84011e02013c3a987570f361ecc227838b0a164cec35983ed0866195a99dc023009e1d6c3d180690212039c04b82f327c93c0660a8c1903ba03ac033806908be039c0718093069a032c01d93e9258a0b223cec02306fa1d543c187b10f3a013c1c4844f01d607a4200806707ce01a4073938b01c538be178820325d6077401192991ac235b471792e714de14246b2933b0f7a1f2c1f684c3267a3bc47808049005606440658393052a3ef404684330872125c5b58b6d0e563c1299ec2f11ada077494c8e2f0406358499d87cb07da130c01192e714de359428585130b36305c609837d2182)) (q (ReplayFast.packedGroup 6 0x67aa2cc533151d515e0638816a88f01248439037288d51563468f210cba1762a29c1d125d551460c28f52833f067c00e46a78d4e1bc213ec37d04f9148630985209e0320dc6c945218a42433c36285270bb514862ee85df0a4e1484780544f8a2a143c74a544d8a0205929e9caf505f62d523eac4af0fa94ec62ce815f0b76400c0f551cf880a473c2404ff59e222f2c3da83b31fe92f2e01493d294b718b49d84a59979629642ae8a5a9797158c2b08bca9c5b513470e85111c595136286850f1c314ec631c85368a0b06a428281649def05b46be446985f201a423490fa8ee74ec43b98ef6a8973eb42de543b82aa048c09292f0a8730d1c1b952438332092c0e04f5385be490a7a8c347029204aa569c31d06162b4a79ecf531ea12b6e17e8317061e2b6a5edd3cd1e7a2f6c5b053cd8db250ea962c705287143561e690d483930724962530f82824c3a60dc4e1183548160f892048a0f1494283510f80d2443a167c65b059d43e623090f8a6cf008c9e643fb824a4d9a13bc21b04ed02be05783fa98cb30846324ca797f2329aa24c069221e0232255c3dd09552e063428b80a7ef463c090810308ca0edc9fb9172a88f012484390cb030a02427edc3e71fb515360eb92988a0f058c2a68506a1df08b48774ba5843e17721e1c3c30bb12d165d18b450e022e92a22c20b21392db62f983530de52d965b38b6508722db2a21c011008925fe10b897ea80b50146d0532f88124cbaa20c25f203150fe1a2835102b150f65ed8f3ca8773cf4a1d8bdb8e0a2f6aa1dc6fd16bd2f6e3858bdaa8731bf43818b54a86f0aec321842aa72709741729346a517008c9c9497da51625f29c9d393009d501610a820f1c894fe66d08d09041233da9a4d28b1b42143c67b528b8a1a1444681519d84be4d22255c421098a4a2c8ce84aaa1ab1b2486a5359988217628ccc59b25a942460909198a09b13bc8264fa1835214142aa4e0f83e24d62678c0ab07360fec2aa803b035200724e4c2e90cbe1cec34842cf859e01d414847f78cee13f43fb49c184160844722408d882601a482e8637280a3ca482489c1011a030c16492f102c2064400e866b20152706209806907ef3ca486b841107ee4fe231bc62b0c6d26b65088a0f0e0627f218dc9ad063627244e082fd1385272618783031391141e2d385068f1b11648488fa10f5903b6076878d19e103b6a1b8d2b01da383aa1bc0f101ea3382a1ad0f1008d50ce0c782df25e241249815431879a1b248d94a478cc21a4251aca35049a291aa17c3bd07760d241a186ae988f2fe461082f1184d2fe66108c27285e2fe462391bb281a300e60e8bfd267630325fec1fb02be008c00785111dcd2fe6a178c21184e300c8dd942717f250345f5802928422ff4263845126762f9c20580fd231550be6109193188d50b6797810d28554cee1408287018e4ceaa15c6330c860a041438411012d50862328283050e5082a14c21b03a614a40ca4bdd836e2f72a13c1050461456e2d283cd22b550963198643018e105a9bac0c726e9446614282810a524462a11c283050e040c0705421824203a2a0fc039003930866108061182950761418281283723bca0cc2fb1209505e189830115b1505678687b70f125052610cc21182a01745f0910d2826311c60e8c27272f3c443db878903fa1454014859d02be4e5aa0ac30722fd504e10c93eaa823057c9c8c0252721503e0fe8beaa81b086c9f5540b861a45fa9f5c1d127d550261e690e2a80f042c118508187020a141439080a80b18cc3218410a8070eec074423188be08c2a00c09305c2025a8c6c1ff23194fbe1e686a30d96176a853c0f727dd107629d8561083a0e92761d0a70935140e281855289973aec2658ec2a7ff437c78a8480a5c3142497052eda74a4dfc00092ed100534062938d00931b26348f88539031d4ff60fc9084a7f70f0424d53f985f2039a24ec49d0f9645629ccc02727313d1e7a38388a6a30b849a853f7a1ea13029c9d3930ead4fd63c4911aa7e71d443f7851ca79f1ac42405295a52a20149e747d389b21f4c83453f185b206ea9f7c6bb09014fb613e87db24d14d16334829e88970f5c1f687cd0fae1f243dd87cb1f5a167421083910896157410085b6a51f156c1d451d983fa167428791d907d946462288efb8b3a3bea870c0fb20d246443ac50df80424382777c59f02be4a3a3dfceef210917a63df90de854f167c2f482a68f7f1efc9a253e783fa080c67b53e5916205b445f507786de186483b529f82be4a7a9ecc4f917854f36010801f1bcd3b9e07c828d1dce013a9e5c10721294ec60fe8172a75b14f44ac539984024e929c7c4e7271d4e5e8bf8f0d060e4d0a984c02926114aa61c283b9078e177c95485dca72b3edc05b45678a22159a3c0c0290f020a9a9c9c7b307194e461468174a65f101466e44d189a24cba998c3db07b234d2551d1ff009128b65518a2d0ac22a9a8d6c0b70a2246b2933c6c30d96170c9334f898c623e22969c36f09e2056a959cc4b2486176a93fd211096d429622c83cd09d6429290cc4092721450e209881ea26b14d4336866b23994296364939283db13840f6507389c63aca7aec6351eb93fb61e083b720a23fb424c4f1b845209aa624c2e7019d304607f80f31ac9303e206806b01251f1603f81ff001e156c0118c0f0eae) (q (ReplayFast.packedGroup 6 0x3f4662439d99ba0e746734553801e154a2cac2e1019e141607580df010a28f2152c2e10a0a0a6c04280df1f7a165415292568b2b0b8451885058b2a037c140862b0cda14140448a2f149528f692b81450549141613482670a0a47fa519c97d1a35165651e91ff0112165431580df050228cc1b28a4b906a30d251ecef105c216543158295019e0d8c018936a94774d440a880ce8b2b16541708a31818e0a6a1cfc3a3073e0f9429c4a1d93c209ba505c67b0cfa1cfa2cac5951415165e29485969417037c7de91c905c228bc14d49f58d721adc74b459585c23d540e8803913ea165462249f585c20a041b28c35053527467ba93f08073156c91180388c5f283c5ca89a6854b0d1c2d0403981be0b8401c866d05363ef451980390cda3ef41b7836505c20a6c04280df0b41068e0d780330aa9021e24d84fa8073037c01c89d11416099c31781a3010e156c92a8281206242f450e8089052a063c9bb90950036058451689f502a21cf430182a51de127d61338a3113ea10fc4f549f593ea28ce301925693eb0dbc4008733092e27d2518ca9b163e078c5634a2d8cfa0d249b546d785c20a6c31582810c0620040b086d6943b0b8414d862b1416099c01c923b02c24dac1b180ce9417021c0d1803913a209bc0c582e10d5a05fc5258a0b035e256c936829b00720a54318808703462744137818b14961ab492a899b02a251745ce8bb108662eda505c67f0072156c170936b06c600ec067808526ee49b41c0855493a318bc0d180df04b209844f086ad0cda3ef44e8856116622aac1848a0a93a3269c51e8309146118be0d1862f04c22784356866d1f7a27424f0c3450cfe06b49b549d18c5e098412c80df155a283c1848b348c5f021c01c80df05c227444f0862f0cda0a6c0428a1d120e060c01d8b06943b0b8406f8039010e27444f0862f0cda0a6c0428a1d118a28b40c14a2f868e495a516c03b152528764e881e3061226fa4f0c1a3010e00e40bf818b04ce25745038a4b13c2021c06f8b2d1f020c345e949f9829648f2317cb2d1596078c55341a383a200e2043c03903a218bc01c808702fe099c4cc81a313c300ec9364999933225aa0d1c1a313370b84067481d9abe01746cc40878a1200e485e90310c5e068c2ad925505c20a040c79377003620740678295010e1cf48e483490c060a92043c18f02c21ab433f8086854b098439e91c909f613e41d482c11d8243e41f182a50982186c6788eaa903b00e4284818f02c2037c40e8603133627460448eda936f4dc408a499b8a1242f4070481d8346142401c80df24aa0a04400867f0c561ab47de8733212a125c4fa899b136d18be28480391496099c282d0311de1068e01c83630a120b840d18267018e0a6c315936b02c248ea0d1c14b028a037c0d183c101c9068e01c85090d5a0d8c33f936b035a09bc10d81ef035e05140b08a4b24aa052c84a836f02a2156c17080c728be0a6c7c093510c5a18bc37985510736465c0d184a5135a3a7c7688ecd28b6384a0d1c1a30a0a1f142a9c0ff01f237ea282c39d1a5a143468b439d81fa339466d929519c5068e9e08ce71a623504a2d8d2080730b847aa862f0c5647fc04492452442312c2ad80df13f24dac1a3834506c6068c0f78039103a15542a983810a0a49b41ce8a4b0c1601440ff934913a120764cd881d16560c24502481d903a158451d81e31465207659681e3159500e61708f550c5e47fc04492211896156c1348039256600fc5bf8e2d103a27840978a1c8347068c1348263007e2a4201cc0390aaa0e0451741a3a3fe02241708f550c5e49149108c4b0ab6068c2aa8553070228b4525839d145f14149364a2d8702099c305850524da0e74547855b14f1068e3568267034628b24dbc9b90aba26da4fcd1ff01120b846259221010a0a0406f92451eaa18ac31789f9033e18e43568267145e266c0d1ca5d0aba158c0d14a5d956626e41868a7e94b3158c54f4a41941a157c4d4499b94820c2c190899b0ac6274a520ca41061226ac2b18a1294832ccc2af8a40945f1ab41338a2d13a326d41908309165d16862d080e0936b28244e8830b136918e60d4863893f30af441a801b002a27e40d882610d5927e600d80150702156c0d6945f0aa126662b188a681bf0b841a180df28ca3d52356ca5914be2f3231cc1af24d912be07b846984261aec7fa40df86860b8414082f90c6a412406f41a3934a28bc1908a5c81bf037c170834305f23d744cc837113f211a406d862d053641b41408635038a1ab431c90f50fda47240d1926d036212bc13386190c2247c40c744af85c20efc14d828123924954300855117f61cfc09584af269d2fee1b881c50af630d206fc2e106860be47ae862d053626641b890f50fda27e423480df2392068c92a825903560984936812b077e49fc39d84af17f631a449e8949086a25ca634c96b18d20c8445c4c69886a0c8445d4bfb90da21ac21a887693f351947de49f593ea2fa407b8bfa93eb03fc0798c68933305140a58469a8ce0d0c79d83c1078a0eec234499386860be2252c993094a27d42548a02894b129c25289f8932726544c984a31331519e17083430536519631682f8a8c73614a30ccbf00be3662a2fc1b11086153c191545d873610b2a2dc6bb01fa102c4f846d785c20a6c336923a8347058436b419f8346) (ReplayFast.packedGroup 6 0x14da4cfc3b90bbe14da4cbcdbf199e01746b74379868a09841bc46f586921bd241ec83d18c6017c633455383a2154a4cac16b1af9264672793c51c8911d62878e6c88e326544c8847508e2267a4caca5314ae11cc4d54991947a268241ec05b00ba321240ec00f10391ffe02e8d5e8fe333cc674479783ee3cf235ec1f51e7918e60e38a1c8aa740c4022454397d22fbc0308bf687df0ee41e385e0854b01740d3c05f1ab903867dd8a3b253612f206fc1510e7a0de201cc2e10072038415e837101be031c0e391fe833f0ee40cf40df85c200e407082bd06e226fc170803901c20af41b889a505c200e407082bd06e2052c0a89255092e037c1f78639034e2c9c21f8b38834f0a94170803901c20af41b8814b028a054406f84770a862c944838a3f0aa6092c55d81ab034e49b414d84330c622c749688ed68a870a94170803901c20af41b8815101be150c21f8a388a8711dc170803901c20af41b986fb06e2052c0a28151032e037c35e843f11fe154c128824b14f62c8c55c91210e4e27840d581a7163e2ca4590926d0ac6494c1a0829b104e18c43fa883925a2150c919838f095210c458d46bd887e286a31cc2a5061a09ec1f782e10072038415e83730df60dc40a28151032e1af45e28a5712aa2894339864d05b20ce43f88639177a15849288827105a1fd43cb877b01462ebc3ff8f5502ce06fa3ffc6310cda10b45dc838f0a851fc616c82e123fe0a6c0b3866d1772158c929882d0ef606fa35ec2a507de00e417080e1057a0dc406380df00720b8407082bd06e205140a5815124aa125c23980e50776014c52e4553a4ae039452783bb00a50fbe15282e10072038415e83730df60dc40a2815101be49541f78b9b174e2c5c5108a5306122a5c8908b9f24a6209c41c922917521c9c5d143ef85c200e407082bd06e2054492a82a501be0fbc1868b0c87df0a9406f925507de0c3458a43ef854a0b8401c80e1057a0dcc1b880df24aa0fbc2a985630ac20c3492a82e111f62c3c588866d0c720a6a2a9c6490df60514928882710720c3450c85530e4e2c6434dc4a7068248ca2a9c30d16250fbe1868a36854b0b8401c80e1057a0dcc37d8371029605140a880df24aa268c4de89b5054a27344c889e913de267c3249251104e20e491489f30e4e27b2152c2e10072038415e8371029605444da89bd13460dcc0a280df054a1c9c4f542a58df649542a986b113a60a944ca89ff1406268419c82d924a2209c41688390ef6459c2f2823b248626ea152c69b04f61ac44e99255092e0b84238843f132e28544d48675094e48a441e883f0fe21fe435e8433054a27dc89089e313f6370451d89f9085a0fbc3ff850b140b014ca3149f9871e0e6c8ed8a0c936b26f4170803901c20af41b8814b02a20dcc92a89b50e6627b44f5ca0f087e27f24dec2e10072038415e8371134b198c51849a38ab6488c4de82e10072038415e83710296054492a89a313c226944dfc0c71f0126965558497137e26944fc49bd85c200e407082bd06e219b451849a58ac628244de89a513d526fe4f78a13137e26a44d2c4710496362a4d1c9a31482281a4d1ca05134615744d24a058ac2158c5024a2d877e4802500c5290b2527ee4f58a07087e27ea4fcc43f133d26d64da89f093a719343298a1293730b640cc81be936b284c21f8a0081c3274c1a380df05c203841e489b481c3274c1a380df05c203841dd89b593f203924cdc1f31a2103b66c78db900c235a2070c2e113f2266c4e983470072037c92a82e124ae038407291ff05363e04008845f0cda03b402994631dda01140c285e116ea2a9c28689b4894b054499c40ed81be274c1a380e501c20b8492b829b0cda198c03791ff08be3e048b9899b145a3b5c51790e50bc207bc067834702a20d9c2528dc101da1ae450989b914012aae4ff89fb0ac62682517c0df13a60d1c01c82e124ae0a6c336803f00a6089c5174aa796ea518c6a9945b1b85266e4e9834701be0b84075899b02a2495c0674a9f87a21762549c5af044529fe1db93fa933703ac4e9834701be495c4cd4a5f899a3f2a4cdc99b13a60d1c06f80c701d6297c02983bb01c9297e075935114ba03fc07e8cb694bb331407c8d4e949f37d407c8d0c947b293c23b8a5694770edc1dd84bc93a70b8401c837126d618ac51849cf868a06ac9b542a593a60a9450949b98e06285a4d6c03707ca4caa36bcea5001e34f22a9c9cd13a610fc4e742a5861626e2042c3cf1e4d00e615280df007200fc0428fbd011219b48ff82191e4e1b5c85e9402810b014c84a83bb21fa47fa01cc0df007202140448a3c80730b8401c80ce8a0b33241cec00f1b3d00e6170829b0cda198c31686310c5647fc01c80df050205441b1814502960dbc9be81c522e61bd45178ed703de099c25289ad1d9a03b669b8e131c7e3a7a01cc03901be0b8414080eb073a154c52e850523fe0a6c36b8a3b01da18ac3368363038a28ba52ec39d01d601422a9c39d01d60a9406f81dd0aa6160430c8603145d28ee1708a3a945f495c07090bd23fd28760b0818e8b2b0ee41e284948aa70b840ee85530cda141414d4553873a0a0419285530b2648840c790bf02c220022a9ca1d073b037c01c825904ce16541b1814506de07bc075937d01ca495c8b983c107760f2479191ff00a6180410d8553073a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c1dc83851486177c30586151ada15446b4853d11820c5c18e830b122e23b44818a4586863c5a521c1ef043a086c65c8d5b001e02dc0af85110f723c343ae831f21bd28e66af83c5070a28e452181ef146e35ac10e821b1972356c011800f016e057c2ad85110f723b9c4af92b50eba350c29a8d6521be03ac8744a438772231c51e8d6b1483085c51fc055197128f61c08d61078e0ee41c285df0c1618546b68d690aa214f44b34a399ade35741bb835b123928de03f8cb903de08644068d5a94631ed478987b7097e03f435d847f0b6b0ecc2da42a783e20a9a517c59d03ee410250ac19d0bce15023f8c08923fd1e061a3812a8d3b066412481ba8aa707442a98ef9009206343368fbc8a9f3fa4887812a8a2f1c8c37944a19f4e3572236ca150fe100de01b854f0741115e29e82a7845e0a9a1f9c3db00520df411792050b3e0a9c70787810f0a1e243c1853f0a2e1ecc3e8880f07120fb42f583f308da128434e8456944b452c4044a218d764c4250ec0a9019d286e2ce82011d4d286607f9082942b080c86249a7934e09544eb4a0d86861cd41ba448d891a49aa504c2e90d1d281e174873b148d280e1a892ee93ff063c91049fb8cc249c2064c28100720b0c16391ff019240224fcc66324490a7633182e3053902d605a8b7a93ef02a401c49f387ea26c24f7c6a71f06177a241c509090527ae0fc929e937f0f6c66649b586de41324d5cbf9192526a62448410901b057c28a859d1e2250545e5464383f6302a320c55b001d11a62349421136911a64da803d101a11a45f08c03184d11a6613863d007a18cc8868fe30daa19044068537194e50b4140846918b631c4651828d0a2a1aec57b4469807a44346538fe3285a203484086330c86106415d8431046231745c989a9195e317c63b84d901fa11a24d4cc5d0842328462c84cd08a203f423d480d807a5034a098ca7101a311c5f0480d807a324c1788bf48a63420464f42858dc63fda01ecc8317f214c46368285191631f42d782310c8218cc286852f24ee256c5bf803d1f990a162988c6d19062fe461082850502075c97e818d0a1231f40f7880d18ae009c8dd8fe3190e1aec9d1480d850a14c4636828103ae06340f78c7d25fa14246418c2126ea278c20080eb021a4a2c5f64531990614c40b38a9317f114c64d48c8d02ce1904319853718fa14540fe828114ea0a0c53e859d03fa0c1c5e54231846220340fa89bf0a6226a62d789aa901b26fc4d485af17f220345fa49a98a6208c44fc85af17f207c46414531846227ac29885af17f207e4638453193d608c465389ef13f627dc31986410a62329c0f7863d0c86308484589a913e650b420c86d503fa315463a86bb08162e7a4fdc9eb194e08c44fc820317d527e611881fd194d27be65389eb046227bc4fbc1fd18e127be6538c210c32183c4f5823103de27bc4f9940f285a422c1098c7518f231ec8ef8c5493e7084c63749ef842a0bc463749eb846207bc9f549bf994e080411849bd97f2327a4c2c53b054d24de2af8ef6846308c4619480d9e6a31c2118c80d046224dc6238bf0926f24dc5fc859b0b5e308411882f1137a18649d98c08901b08c45fc89372826203430c898526124ecc63d498597f24ecc64e480da10230847f18bf90b3650b44068d7d1962325c630898520f120364068bf8926f24dc6548bf9184208c44df8c79188e30147f18cb30d764c4464c49bf988e504c6024985930a26fa4f4c6fd123d27863bf882f24a1203661392ed185908c6619893704622fe42d7861f189a075c4064231926e08c46198c4d17f2309c406802713c24b9a406cbf9184e4c2460e42318462316c99d89b4846308c4610880d13d2043c08889ea93d308c440689e91842017c7f18be6901b203460649eb80be2f9a4f4cc2113c70a041438f0e901b50ac0808c20846308c462b8c83184250b48dd423199062fe42d7863d0c66190c038880d0462321c36a8c7d0832516a406c9371906323c610880d284e321a406cbf918421aec991880d0eba41a40818bec93c3142497e49d382ce088a4e6cbf500b631924dfc515192d26ae5fc8c8293534f144c28c96926f26ac49b89a9194e46ec6198c470b3a26f660086410c662fc4297904100522fac0e892fc935724dc30591ba926f26a4320863305720adc15690810aaa24dc2d7910d07a2182479a8bf900aa1a3c1b981e118e2320c6568ca50b920d6c0db8a49148615745224937994e26ac4d489b51fc619043198643188630ec297942d184e303420c850d081624dc5b48fcd007a49dc52881b7183926ae4d489ab137a501ca098ca7210226fc65a8ca318ea328465883d709ca47624dfd413210226fc2ce89cd285a4f14610903f005231c24dfc59d210227349e289bf207e00a462a49cd992631bc64b8c9d19220f5c26f91d8937f4f1483c49bd935626a431249ab935218446418c211fc6321c6108c8b191a31f4a16850d18ae167483c49a98c1e20dc4d481d725fa15fc2c091bb03ae26ac4dacc21186526ae61380490c860aec7f1942d284a10b462e8b65028e508a4d4c60d0c0e183c4d488371356329c60e859d25fe309a4d5cca71b2a32046418c211fc6321c35a859d0b72200c9319421191126a630791ba907b137c2718e288a8720f42a149a59a8632dc02e8d4c93471abc80549a1a142) (ReplayFast.packedGroup 6 0x69c6b58d5d041a044c1bb83c5003220cc6ad86a31aba1e140d38d6b0226357c1c08d61078e0e141c183bf1832305415882af046e274c6b692ed045e35a446b8581119d274e4e985550bfe1c9c30249d38a564c7a419c1a713a51e160d38d6b022600543c28a411ab620cc10988bf13d20dc48048fae9483290400d8113147a20cc1b84a41834e0ee451b8f27197128f616e82e5032120ce08983c5003216623c2c1a71ad6044c6af83c50036006428a8d5b0f0a063c0c88a4305ba1a8a3c2cd5f034e35ac2868d690a2a356c08983c500320b940e986a386e216661a1834701d1069e2cc8cb90226358c351850910661e141f78267034d1e1641985090b3232e40898d5f0036306460a8a490b9a0ddc134800f031e1e12419c5090b3232e40898d5f078e0ee460c8c150bba17645248377001e086c3c2c5111ab51a8e6b18d5f0b3232e401183c707720e141df8c19182a0e2c3dc875d0d461e142ee90b903de304402747859abe166465c83811ac20e14152800f0c2a182c6b6855127591a8e6af85991972008c1c587b30f9a1edc3a683811ac2358c1eb87850d4617241f682a5001e28f430b860b1ade35b438490448f0b0e046b083d7070a0e0c60c8c15149219946b786450d86455c6b246a38b3232e46b18113078e0ee400a83810bbe017c6ae881d04c64a3c02245998226357c1e383c507720e141c183bf1832305497981ef043a087c6ae83771ab62924014815f17ba35a430985d90a12149c1c586450f6e1e249028d6d0dc220cc2cc86ae8a4316740fe85b682e70c4c47741139abe044c6ad8173272e35aa0b9c1731aba14848868cb88a43044c6ad815f0d46357c014838b0f721d7429081fb009e0c4478641739abe148435181131ab600a41c582550f6e1dc410281728d47357c0898d5b0a4214542888d6b1ad21a8c30986151ade0d6c6ae46a38226356c6af85151ad614442848521078e0ee460c8c150bba17645248d6f06b63574007821d1971044e29086a31482290c6ae8113147232e2089c1ef0a12357c10f8d6b0b3a40fc0f7821f1ad6290c6ae835b1ade29d46af8c19182a044c805852b14a1044e6af80271a8600146b58509078a0e141df862d0a5e29ec3c287b3070e100420281131ac929ee783911b1ada08b44194a759abe167428483c5070a0e0c60c8c150d6219949a18645004e1a9487e8d429487086c10c8a371971290635185091abe14849798cb900460e2c3d987cd148629046ae8d63146e09d41c08d6107ae185c2e283ed1ade1c3451e4a438a12357c011838b0f721d7400c818903a235740fa88b71162013c01f80eb109202440398d42948307d412a88908d4714843518cb91486087c5204a438a421a8c65c8a431aba35ac1ad8d6f14ea35746af824d04aa224c45188a7047614343068d6894eb357c3518cb9148635740eb8a519ad2093488e4a438036086491d4a418d464bcc65c46a380361a8c0f781f524763572351ca410d460f1c1dc801b14a2290c10d90c30325294635183c70772006c84c8d5d03ae0d6c0c88d6f0cd24ada351c3c70772306460a8a410d4642646ae835b1ade292495b46a3982a30646b486a30436290e6ae8a4306b635ba351c3c707720e1400d8383070222fc0c786a30bc23e5c7c588c10aba2312521cd5d1ad20e046b083c707720e1460c8c15149217643048d6d0aa208ec117853d11a9290651b856e9473017c6b14a378f8a357a2b7c2a51ac514862908d6b0ade27a46ae8d5f070235841c2890d123228dc48a858123f235a429781870cbe226448d9105145e1584401800107aa426a51bc5211ad615bc4f4890d1232357c28a850d1ad2162c2c7857714a2246c44c89170bca0b640cd85410ffa1dfc0df49e9946e357a2b7c5211ad60ee452088b48a43148445a856f03e635722b7c521116a0f1c1dc856f1ad242640fc8d5a8adf15bc30589188adf156c1c08d61070a28e46b64521870235841c2856f13d214846b68a75148528e62a88a3894eb184c48c456f878a0ee41c183bf183230549338d650ade243c52ec667082115be2028d5e8a4314842b74a57a4e2011a2b7ccb903de357c1e283b9077e306460a856f24ce41d2524c6bf0d8a402a2b7c9e90c122462290c9e91abe0f1c1c28383077e306460a85211ab629240f7821d1aba057c8898d690c262a7c293864514a21b843a0856f0bf529466ae8d6d047608bc4664a4993d20f1c1dc85df116a185c1028d5c8a430e046b083b90706306460a821f0a4246cc6b4898d147235b2521c5511ad228e629e891693d328e45218a4913d235bc6ae835b06ee0c1c47b82890d6e35ac00d8a511ab643d448f86fd1232246c2e4819108362432528cd5d06b60c7c43386b91aca0a340848d4293d335bc51c86b71ad61ae46b28a49148635741ad837713d223dc18688670216305460c88e114a20f1c1e283b9003208840c5818521fe03a42ec8915113227e448d87090ac6244c6b486071fdd29461e383c50d5e247c80586fd0cc6246a4f4cd6f148635741ad837711c229240f78a390d72359435b8d6b1abe0f141dc838507060bcc5278cb90046487c07580f90936350c20790bf1eae27a2527c21f244243d44f44a499ade290c6ae835b06ee28e435c8d65116a07d41908cb90216219a4f4c9e91235290e6b78a390d6e35ac6af83811ac2)) (q (ReplayFast.packedGroup 6 0x17625f6c2ad0c661a3a5f5c1e50c160e045f0c3a912552f261c08da30a7a365a194c32912cd2f1e46288c10ac2224252bc8990e1622a2194c9650e16245a10ec90d125a1c2c49741e58c2a159c1e383c5077e079415a82c10cf619f45c88c9b12e225ac36d87030e0a32544a889191fbe05241ba41e583ca0ca410e8cbe8ae315c4022483d8d4a5062194c24308d218541e383b921320e0c2ee85df1f2a1a94461890505fa0c0c48c924511dd07960f283c7077242646b941e58ace07941df83b9048611a41c283c706523f9c41e861509f6254241ec83d1d1213a4715432983ca090c2348615078e0ee41c185d90a4e3e541948567002a07743768b170b0a295a376c1dd002a010417381ac8653159c1e28383002a0efc1c081dd06520c9c27c8b170082471c8e486030dda1302599c96d11de0c1c189890512320d0c5e44b1792da25ac3858918865316147e28690864f0c9c4a841e5848611a430a83c707720f141c1801500320ca42ec8f9503ca077402080e70f470f1400c813f01d10c9e4b6870912d507960f280eb01fe03e41938b331bf50c9e5998b1683cb07943d1875b21bd07962b38615078e0ee487a8bcb05e6176410883270d7207945e38105162d2f1e087887483cb084401083c7077e013c0af875b0f1227ac0f290ef1d310ca61088021077e2f1c027875b0f461e243588615078a00645f082f321ea1fb419489eb0696467c080828d226638025f0c24308d22f825f3c9710e0a25aa5f0c3c5002a00648cf80e9161e047c09f90b497a723a438388f489c7138c4894bcb92e21c044b64bc985d20dd25e3c3c5003203ac8cf4bbda1ea3fca5dcc92d0872248a5dbc3c5077e48442604bb1834a1562406c6690321159e4068567132d20364068dbe975f44341bb4b9d851a46ba5cac8e1171f0c1c47b4b7b8916022c209480d96f636548868b7b1b2a0ee402a8f2703de36946ec880d1b052e365c682fd0602231a5c6c8b5061624725c2cb83116a0c0c4704b8385fa0bec4584b7d90960bf44244b7b8ace01840d34b39801a05c236bc84910c201cc45845679b4a0ee48c78ccf16722dec6ca80150702008c5be83230dae06cc0e88ddb1b66159c6c14b7d96722dec2348d950f8a0efc1e3860b17220e1400a838106463c947cb8b7c84af095c2ff4b3996f636542ad800f167244346674b3987722e0c7f18f3716722e0c7f18b7b1b2a1b4c1dc8f2700a63cdc7f1801520aa07742098297008224f4472814b0626243a5c1c55b16f636540078cce93730b644dc4b7d8bfe095c9544b17878a18b458b4b7796ee333a5bdcb77199e0ee48c74b7780be36fa5b8c2fb12112d9649a8b4112752d5e00a920a96830e0c1c084450872213c8e38932967310242028e10966b10d422188509667005482a8019018e49d48654b3190ce23dc186891c965f07f49674b2d82fe0072595c033266d2ca65a8824d15912c961098d7c964303e486f4b1f88be502258ec4ed1e952c6e09091729633137c9c54b17879a18ec361908c962b0a1c8e24b138a523322588c6eb22650a1e143806f23c52c3e08e92c8961b114426491d296170f649564a1f943e03cc07b80ef19b92c1e3f2906295ef1cbc504439d873a363a556caad15621c0c54e4aeb8a7242b40c84acba4420252563c535043614ba560cfad0fba137c35a847920fd2aee2e6872b0da52ae6350865d0e2e1b3a55bc491212d2ace17282691f512a9e39982dd149b09849a34a1fa1ee334407e8cee94071a9436a49e791b61c2c46c423d8e3208f24dcd30103852606017930287eb12cc7b190ff09ed0cce173834514060b2405584c085af0b5c0df8793059d0cc61748690849304d46b141ad819e0afc1ba4131830e14ca044c3f516822e340448b8f0262279c17f831116162bac352866917161cc47b74131971a2d041fa8089171e123c5c587311ef502a62e9903a81130b54385831906260c044f38aeb161602244c080a9149a2a9c97d40a981522e0c336818b154e0a7a054c2d524a620bc3d580a905620abc0d68ac11566287c199813106c2090c11b40a9a4a620bc3d582d501522b040d6c33104920d8409880d3143d02a61a582f90c5a2ada044c28112620b8404487f122424bec0b3817f1706293405492530ac620b43bd917913722e14560834b03592ace85b80d3171e0c644f343f5971a0fd45598aea956f2a9c14d4ab396fa2acc222898095672df421f925516e10fd65c68b4116fa0c4418989e707ea2e3a555c4911e7d0fd6222843f13022dc421c808b0922199c1fa4aa7811e110c5b84a9787b64692549c64b0d0d2a2e126833106c12a26172826306e510560a5900887eb10541fa8b76950f0b741b84a7d833607024bdd0ed07490466796897a8143028408c479f813a1e7a53dc2dd06e503060608038835b19fc0d682c894eb16041d44a518bf606b430048339f4215541c2801c8c4f138c9c5451f805216740fe90408a37146c313851e90471e5c35ec6bd1046340a3c6c8330f19290e5df8bc10e162d42520d0d50c2634048a24a3f836e159a51cc50f0b7928de5e38bc90e162d5a4f4c2b3055e04aa4e9c14d247d20ce4198a890dfa2a1a419c7050e022aca3c6cab715161c2c55a478589b209fa351c45909d61e3424941a7834e35ac1dc86a3146e27a451f46a38772357451c8cb900aa) (ReplayFast.packedGroup 6 0x293c15188e0949f172448a821f02da35f4303823b18f50a8e34785cd123a087c17681b30ace293c59880150fe201020e1c1e51b0906f60e182a3037923ae9f2816902d623aa62cc905060e23ba5f3c15100811a3e12281e50ace0d5c3478be71cda31646388b170b0a24aa638c5810afe087262cc2ed0366006c62c819102ce2f9c347824505a616bc0e18777217e1fac64e851b12bd31665f381e50ace1a3c1f783c7077217641228e6d0c0e0bb40d983c50032316464b8c99244232744b9895518e23fbc64fd0f501d132762b3870b0602322c64dd0f5120d32662b388f30e020c0447a90f511bd325e3868c81244223ca641cc8312ee1c1c4aa4c838e1a1c044ab4c818e1a1c3c4b94c5f98be25cc387895497cf0954176468f848a07942b3868f13830d6c736468f83ca159c5f3868f050219a44e0900b0d421a9463f82fd120e1c144854c7f98fe23142e6896a98ff1c1463888c893830d6c63f468f83ca159c34782ed036626ac5f381e50ace0f1c1dc8385077e23b41ad8c7f1c8a3f9c735838309b6270452e838300320e0404a8097238e05344a98b6518fb10d44a049c19cd6104c4e08df097cf0bb40d981e50ace0f1c1dc838507060efc00c867b0cba3c1485f8fab055a26ac7f38411012a0d6c7358df11c8a2706203828d11c926ae00d8529032117762ee88a08d1f0d6c63e45dd8e0e229c8b288ac85db32042ee868f1e0a42fc15682ed112a320c17d88968bbb1a3c64089c1154e159c1e383b9070a0e0c1c089ab17ce45942fb83530bba164c8ae90b728a2324c3878951095a251421a8c95935224e2649c90719230bec4784be78ace2a9c34789ab17ce3244454858f1259324638288ad0b1e24c25f3c3c707721774638896a93571a3c64085670b8a2f9c6408aa70b5e0e0c33e86a113563e52347c68f154e226448c8c8f8b1e2432644c5cd123126a633389a899031a3c553856719123204646cb170b1e0872645c9750e0225ca644c68f154e159c52b88a7190f162c44d49c183ca2a9c4e08893114e181c63b4c838cf60f1c1dc8385077e1a947f3904298e31c2c38289770b9a25c24e0c68f154e07942b389c118e2320463b8c0c99030f1c1dc858d0b0e176263dc8cd18ef368c1178d849383159c0f28aa70d1e31dc4e083b9070a0e0463d90f5231e23b448c88cd123e181c7cc8da30bce245a63dcc770ace0794553868f13820ee402a8f530b9a506c48c4c7985da3c12636c019078a03a24e0c221138231b463788b5118a3d4c38288c921ea2e144594c7783ae2a9a476c35b06ba387a347caa703ca0f1c1e283b9070623b4172868f18de0dcc1bb82c1056e0d241a186af1f2a17642c781d7077200541108c7580a6052c0214c71878e0ee41df86070bfe15cc2ec4c6f878e0ee42ef858307dd1a3e47682e5154e0794347837298db0f1c1dc858d0b0e1772347c1d7056e0b040f2834906ee0d141df868f18da0e141c083c707723f9c15f83830442014c79b9241085a3e8c0a5914298db0f1c1dc85dd0a5231b4461468f870a0e0430385cd1f3231bc46088c90d1e22ba637c1d718db0ee461348ed954e07941c2838118da229c3038373057a15644764c6d802a40b2634c7091225317e385870d12a5317621a891098b707941e280190b3316641b94c09868603a2553c2451b3d237646d88dd0dfa2362476c8a5068a0d2444988ad145a1a3e2f38da2848b07942ad8c090d1e23b462d85cd0b8a2a9c1c2801b070225944ae88c50aa23e5c2f888a9031e23640b582451c892a9e3478c5b0b8a17341188c090ab607941e383b9070a006c1df838118ba158c553867d0d423f9c7b5819318be31862f7855098bf0ee461388c0954f17142e6856718c21c1462f8c69114a2a9c5168622954f0b9400d8aa703264672634c38507021554633c2b11e6131861c2838112d23e5c4564c5f870a0e0448b8f97113131762e28567070a0e044ac85510aaa17bc15882bd12c20dcc382891498b71a3c1c0855b070a30244768c5b18ba15442f885550366006c00a945e98bb0e044b2856312b229d44944c5b91da1a3c604855b0ace316c4b2832912ce229437e8f8512d1316e1c283810aa20e141c08f970bde22a445586fd115923b62ad8385070223b42aa82b10d2931661ad83131c8a257c0b688aa91db156c40d868f181223b462c85cd0cba230457b830f122d31662ad8c090ace259c62c89690e023cb448b4c599812259c2ad81e518b2483c48b4c5990360c4c4764c4d895a10a2347c55b18120e141c089630aaa0ac43478c4c98ab061c0f04bf597ea25aa604cc090ab60f1c1dc945518a9315e2af88a698ab3024626c96b0d0a159a623c67d0d42402a616c91b0aba2452604cc2d0ab60e0460483a918093116497831311c5310e9c98f851459301660289269813491c616855b0702310c2af8c089887156c00a88a30aba48244544c3580ea379a616c1e50b923072613c05513832704684820519ed30761dc805528c53056496892f0dfa24c2606c9e71199295e52b88aa98170e1400d917717d7197c29a41e5870207941c28beb0aa230346058381075224a2606d10d0a09302e5f58bc898130ea44934c058aba24b2601c01b103630067c8818c97f7078c46c4bf792d6258c5fac561114d2fc61e383b90bbe096458b468f878e0ee47c7868f0cbe))) (q (q (ReplayFast.packedGroup 6 0x25cc16a8b17070a0e040c281871f320994479895f0652193c2ae84fd0a3a1fcc3a7829106b601c47358413080e24f2652c1c31b4208044634b8d8ace25cc382897700ea0e1400d8383031e06343368f57171a24224f3c1c30772279c435c86b118d279e2b389730e0a25dc03a8b1718ee09944f383530be640624f3c56700ea2c5c63b826513ce09346c24c778ace25cc38289771902255403a8c5910b20534089888f06aa029c259812a98b302e462147f1962e1fc462183b925f609941158f3711d930d662d8c59192e488464b8c7711e6070c630895f115605b461a82ef0d2a24bc650c58b12d930d61c18c35193319842084c3590b2006449e8acb186931861c28c60992f070c2b383850706325c0c5865f11e614bc2bf8bcb16e33d5c5b84c97803642fc0c88c77883624ba62ccc5b0036316463b8193031e206c2c6896c98ef006c7c890bf0319318632f853698b3316c46381c318b1316e0e186d298b30ee4435c0550cb11a3e435868e9667070c4fa8566822704cc089486b80ea219c2b383c50032232c43588770e1e1c14437887b11bb3b8c071486b80ea219c46581c30ace21ac4378707157221ea435c07510ce232c9528845091221ac1e283b907060e049ef82b3085a10dc43648cb8ace0f141dc8383003221e424d870b10ee27ec85f86610ddb024420b468f8386159c36989f510f1187600c83c501c501d637680750597053c00c83c5059508f64b589710dfa25b203ac23d0ace187446e868f119601d44a8897109221bfc4b648cb847a070c465856680eb1bb430e8141078a0efc46e868f097a052c11e810f13f225444458855127223bc4b88075094e37f246ec23d0c3a070c2b383270da612444a8896b087e24e2347c1c315720ba41dc823d0ace0f1452384930d1d187659986ed047a070c2b3801912a21874048809711ba27ec33386cf0d42316230ecb330dda187400a801905ba030484990ca98b325c4381896a96670f1459981c307721b4c24a86670706105a599c23d0ace0c9c4fc887512da0c7c47748dd8ace0064048809702a227ec19346ed847a0ddc1dc86ed11ba3c9c62c9221166531661dc88dd00a608f4376896d0ace0c9c4b586fd12e20d2487a916918b1315e00d82e91c5d1bb61bb861d0ab620740e186d306ee187479786ec901b006c332880c8cb34f9c32c4c43802a0102613c3c7077e1e761a2879c983b2edc27c4be7820e04241ba92270686496a5e3c3b900a508f611e852b047a237630e83770ab6207640e8cbe8a570ee402a852784ce0dda11ec61d038608f417485750a4e099c9079347145a1882293c61d047a162c33d82310a4e0d8c80945278386187411e858d25e6006c8bb857505d223749079347115e28b463b423d8a564bcc30e81c30ace00545e382690c1e0d8c29388c5047a2f9c45e423d8e061c24464823d118d2f1e60e852b8386099c29586d31fc6089a502c053044d14ae13382310c3a070c2b383b900360e0c3108a0503ca19f41a48f8506e629ec15982e7044e3cdc7f18223032214ac80584190dd226ba502c3b9029e28124ccc4b31ec52376a0293f88cb334740fd8e548c3b070c2b383b90cb2368446e826700aa149c30e82e91f1e1adc463461d8cb223741dc826700aa070c2938d9f0c3a23145e3899911922a9e1c2838118c126660e1865911ba099c1dc80550a4e159c1e280190dfa1c0c46388bd2472467a46ec1c30c4a196230ec38507023e5c62182690c39196646e899904b2098c0e185671b3e19644b689ab8d6e368232cc3c7070a0efc1c0865912c6154430086a115721b3c33282ec9333070c1dc80550a4e230a46ec37728c6070c2b38fe311971b4c347c9f512d9196662b8bf512b6197c5044527840247d2198c95b0b6625b2176c99912b5070e0e18aa6854706cc63d4245829601020f2c1e5048a255c37e8954848b1c0c384897683cb25cc4ba86ff12a5070e0e18331048a181c15181e50ace0bb416e8373268e0d2463b88dc85db0a8c0e182450462149c17683c7078a0e0c160834906861abc7ca42ed848a149c2c082ed03660794151801506e60b9c023452785da06cc4d582450c0e079411d8c7711a6232c0b68d728387091430382a303860bb40d981e50b9a1714347924511d6395c63381f3045e22bc28dc345046d0cc615182e918b5091615183c7077209142ec85270662091415181e50ace0c9c1e2801906ee3e8c165c14901c5091617681b303ca0ee4122868f184e230a122c2a3248207941518c6705da06cc2e98325048a16bc1e383b9070a006c1df83810b26325c2ac9133068a4d1c53d82ad059628f47f388ef12b60e0c0b686590a36394c3f9874f052201c420389390cce106264bc2ed0366174c19282a303ca0f1c1dc8385077e00641a486a114f60dcc4d582ad05ce3f9c84b809512b623bc42a893902da30d263dc01507020c8a527c25111691a3e00d927285471a3c0e182a303e622d2151c1e50546088434781c305da293c12588cc949f293c0c583c718f60ee42ec85f10d1e293c0c5891505da09140b385af0a36245c3f9877f217e246c16c91788be30e141c085f117a931ee3478c88949f0a8c17681b303ca006c52785d31ef9293e17681b30ace0f1c1dc801b149e06444d585c928aa2c5a527c2a303ca0882151c68f12321a3c176824503ca) (ReplayFast.packedGroup 6 0x31644348c9d18b21b3440e4b8d8b92300259ac3830916326240ec35702262212366cc9d18b200540a680428d1f0e141c089291f32226a0e1c1e31819065e0cb8567162e0e141c08559065206740cd8c0d14ae0d4ca20414786aa497a03ac66f083101ce49c807711dd01c62b381c300e203ac0a386cd103a2e3462d8c711b4201cc4bb86b51bf6104c34740738ace316c0398071103a1c0459a407380e203ac0a38c5b171a31c440e80750386159c48e88e11b421ad46fd807300ee212c4fd890e98c31b3c48c4c5b98b6051c32e867b00e203ac1e283b900324f7c156902b20152e3640e814700e203ac00c8b8c8d9b20740a3807101d600643668b8d812e27ec04846cd80ea1b345c6891d028e01c407581c30ace31c44fa46cd828e01c407581c3078a0ee432e86a1188e1b3415693de971b31845c64c71878a0ee41c1849b18d3198420b4c61863201c25c6c071103a2cd618888f2966725b43868950903b42fc0a3c01900e203ac1e280e700e203ac03a81c30ace00645998813028e26ac352818b226e025c40e863c828f159c03a8b33102601c407581c30032246c48f86fd123a1a940c5913711c2025c0a348139966204a599c0750ace0e141c18f5716662cd462f891b18d2247259ac07101d6070c1e283b90cce12543694b3380e203ac4e0c3c50032039c4cc80e29357322c385870512ed23b64888439122521ae33383830821051e369856700ea01c446e80eb077221ac48f8703122612244878077028e377c079805319ad051e00c83c501c60e0c1c0814723d610b459a48dd84622462435c6a10cfa03ac1e283b90032402c33388dd092920762b383830e0a20743338416903b070c369807101d6159c1e283b9092a20741ae831105fe377c47a88df09da3d8a40ec0eb078a006446e868f927e01dc47a463d862223c20c5c6691f7d01c603a81c30ace0f1400d868f00e226ac31e886b031620744e0848f092232cc33e86a11666254c668823120163db4406819303a623b2599c56700ea1a3c03889ab0c7a21ac0c5881d1382123c65986a10cfa1c3c4a88231201620342c789249383006c58b8c8d18e2064240ec18b10d626ac0e18385103a14bc33289c111e20c4c4b949e783c6326a4e0c1c30ace21ac03a881d070a14bc3328b17135618f43858705194a25dc0c38aa714ae0ca42b08d9e903b062c435863d135601c434780750386159c00d81910326279c40e870f070a0e047cb848f195a25444a782650aba27024f3c18b0c7a006c0c9819110d626ac038868f0386159c1e289e7091e12444a98cd104ca23b6476916d044d279e31e818b00360644435819300ea070c2b3881d962e0994312418b8386159c6d086b703150a461c2928683170a442b3886b00ea070c347807113562dc46308a570c7a25cc5c6818b12be158c6cf429198c2159c4d5886b03861a3c0388b710c7a006c2ad8b330cda063c4f3829111da086440e4c618386159c435868f00e226ac5b88da10c7a06240c28ca50e1625742d988c496671a3c31e80151f7a424a435c63d0386006c599886b186b4eec600c3850cbe15fc297486b935601c434781c30ace21ac2478ab90d9d21ae31e89ab217e21aa599d0bf248e26ac0d98c610c7a21ae3f88173192d1fc600d8c01032518f631e92210c7a26ac038868f00ea070c2b383b916661c2c5b887f110d52dc65b88566966718f44d580710d1e070c2b38b3316e3123c3348f7719652cce2b381c3186a368231ec1c30ace18f46588da1186a18f4599850919621a3c03885671356317c2458671070a0e0c385870511e62dc44bb4cb18c7a26ac038868f0ace123c6588cdb92a23346387896a9963159c4d5863d0d1e01c424784911666070c65a870f11e233440b6816f19622314132822b022223b2668c3b906ba454470c4cb5926a254c221843510a648444a04cb39966255c382895299671c3c38389749963228438788a898f3228438388ac98c331e445346cf92e21c1c4a8463d98c219743478071091e26ac0e18567196218f43674cb18cba19ec8058ab90d4a2f4c17d88ff19031c1c4854c6193ce24bc62c896c966726ac038868f00ea070c2b38c81166632c46308c7712b532c658b8a57195e257c385895c995f160c2994c81870a123c640936d195b2534387895c990331844a6870715722582599c9ab0ace2ccc4af870b12b6257463bc92718b30e04626c58b07512cce0e1856718c236845998c358d6e25ca599c567038626ac63081b30d1e1c2c63b49ab80ea1a3c03889e7123a1244487848f122631344d5807513ce24743478071091e244c59981c30cba1b3c35288f7170a406c1144b3380ea070c2b3866924421b3c48d86a10e06247a4d5c0750386159c59989ab12392cce59980710d1e01d424784911226243c48c8075003630d421f891b1ebe3d2261ac075186a313621f891a986b162c4864b3380e21a3c03a81c30ace0e14599848f0cca1b3c489852f0d42247c38189190afe246a599c075123a279e0e189ab0acd01c603a81c300e22ccc369891c8fe71644486474f8a3a2442038c1c30ace27d4038451d87060e0462643f598c2230c4ad85b31b4101c60e186d3186a1a3c03a8567078a0064640897312aa1c144bb89e7194a01c414888ed0432045487a83f501d10a466408955029a316442c407182ce)) (q (ReplayFast.packedGroup 6 0xc1c47a4141828202741748372828300540a092f3178e098c1224141837605044b88363013a0ba40a189870a2d050e0a0809d078e0ee41df8381028609642ff8f670bb202740a1826318ae08a20a1c143013a42fc3f84143813a06ec1e280192442065c87a823f03760274910819721ea070a0a0c09d03760f1400d80190afe099c13489ff0286050464f819791920c7447a4143838643d4464832110f504c60a2814b0c39027604e856702620c9c11e814f138104c62b382cb0e1204c404e8143078a00641338519032d070e0e18861061a22ca0e1c321061621920cbc1e5117a43d418588fe828705240a0832710de099c19088bc813b159c16587090376027c48f8913013a050c4e0409d813e0b2c2b3870912260b5c42585c911ee09ec16d81bb123e04c412186731106027419c85f3032e0ce404e827b05b62c5c121867305561dec329889904ca097c0e188b48ca70b6c34281c08be72c5c2f285f30bde30348df83288b9306ec04f891f1ec612b421e891085af159c1658709013e244c0dd85c9123d04c62b382cb0e1206ec04f8131123e244c16b8f63095a244421e884b0b9305344e042d7813e04c42b382cb0e12244c0dd891f05ae0534425843d0e9d0b5e04f8b308263159c1658709078a006433a8653026221bc11fc14101d104c633981bb0292053c0a8885d10f621d4432884506720b5c11f827b05b602742f285ef10c621cc0ce879f0f1e1ff4123824b22de218442f88710b0617240984653878a0064329856721ea079233ac56705961c2433a869d0cf20c7c4744679829219e234ec34314f519e6075861c8ceb06ec186890b069229ec18f88de85af054400a9248847f0d240a880150be608fc0d08040859706ec04f891b12ea0d2416582dd06e6027c48d82cb05ba0a040dd8975069219f42b382d7029e052c193826920f50b5e04f891b037625d42b382d713820c9a16bc26704c223144f388d88597027c48d856711e20b2c34e814f0cea0c9a165c8f1013e246c0dd89750692159c00a86cd064e3e1481683728377027c2b386d90376079411e82d70dfa246c16588f10cf21b360a7869d863e21da33cc5670dfa23c41bb867584ce0c74462465b84ce09845fd88c4859706ec04f856705ae1bf448d86d9047a079416e82cb06f229142b386fd120e23641bb826703c6231216bc56703761b640f2809f078a006448e82d70ca7052428cc14f01c50b5e2b381bb0db208f40f2809f123a0b5c16e837911b614648b48fa30686099c484864f83c6231a28cc56703761b640f28519078a0ee4043451985ae00542528519263a010a2bac3c7078a0b041a189a28a33159c36c81bb05ae129411e8015240d12961c1882085af06ec2b386d9047a0b5c252858f182912962b381bb0db24c7460a42d798f622ac0dd897311e6193c168809f123a159c36c823d0ab60b5c4af816d182a15dc4b384fd22f21dd43bb87f50fd62854412851911b617942d782610c410b5e0dd85670db208f42c08c148377159c2a081bb094a198449c90bf0aea23cc32d8f2d1392156c16b892e8aeb159c0dd84a50cc224e432985411e5a27242ad892b05af106c2bd856712da19d434c88ef12b6229c4b1827902da13f40cd82d7242225141f887510fde1adc28c42d791de0b5c42a44a592da1bfc4a841bb8a823ec4497857f18ee15047d885670dfe06ec4928661124106ee2b386ff0a820ba433a838307022494796855b0aea1634494889b033642fc4718279059a05b40dd8923085a48443ea809b109a221416783410f2106ee0b682cd0336159c37f89250cf21dfc21b81bb109a090c25246798ffa285452688ce8a83027c48c821d98b2243204fc567013e1b6438089ab17963164497409f86ae159c04f89770cf22c5c4b986cd12be08742ad855d154e0ca210ec09f12ee159c33c8c5f06ae25cc16a86cd12be087428e8949162e0e0c1c087f70be6150460687fd0efe10f421a83a910b224f42c7882114ae23cc0b6869c8fef027c4bb85670cf2317c4b9851d12920e0c8888909087a10d442c893d10420bec4794541962e17942f985ef181a0ca40ce85408d9b0d5c33c86cd0e191e6600a80448adb15b4553470d843a159a366c6790ace0d5c58b838114e919e604f86790afe25b233cc09f0cf225b2330c383003227ec3308a47166a0b8c3764679813e19e42c5892e8cf3027c4bb867912ce206c497841b11e6257c00d88ab032224da33cc575154d051e2c59264813f159c3868147013e320c5998b6d0d560c0447f409f828e0c6464e88cb0d9a207462c85f1126214745b6862d0d2e1aac9388fa511362484493884d124623e449482d30336194c04f867907e209ec19787988d9b159c1c283830cbe15fc62d8bca828f0c6464e85670d9a2e344658c0b028e2f2c62c8930828f0f1c1df83810a3a26647f781470d2e31c43fb8f670afe17fa638c3bf16ae31642bd92608fef1794495889b1242249c49188f90bde194c1f8827b0fee24a2605c41b1262051c3168fa512552e362b3870d17191b3664e85670e1a1b345c6cc831666491c6388c0b129a15fe5c6857e98e3159c599858b1249302e28488a10036206c553819111d224dc4a746cd8d9a31c2465c3830cc22cd446584108aff3e442bf8c0a98e3207464e4c5b9eae0c04482481da17e05ca366c319193a) (q (ReplayFast.packedGroup 6 0x177c3368263053b23bc189891882e701dc12d855b12da074400c809b125600fc2f182cd04c62b2c48c829d02e50b361e383b90bb20fd44b642918bbe14ba12dc07703ba0f1c1dc825b0bb2374403b829104b625b44ad8d9f04c624649e2818502e50aae75181d127890a4612d83c70772176402a829105530cc446142919a721f14750425b80ee07744b6838504b6098c56389190cda05ca12dc96d078e0ee42ef88c305220c7447741999ad236e402e8cc8825f0e1432386510c9214dc4ae4077988601dc03a825b06de04bc63d86190ab61bec1e283bf24220aa439d8723096e0b8c15589571282221c1a084a9246620fc3bc80750e76090c0de8167244223a4166831d038222f40cc825911a10aae155888a85c7029c3c042ab826a069a154c07700ea31ec30c82a9242225444a2843912d50aa6908825b025e01dc03a8c7b0c32156c37d82430e5225ac4b882ab05b219249288699014e209c4168f5110721dec24f81c105521b7a169c975129610d449f42ab80ea1bec4a2896b12e2222c32492510d320d0425493dd104d09ee189830111bd096e03b807518f61864139812f0ab61bec12183850702096c3a085f7123225ac4b182d30c9249440cd881884b7090c03b80750df631ec30c812f04b61c8433d8469070a0e0c3448645078e0f14133c6af0ab624644b883350f3215ec4b1819b22f6098609981371116034c43a425b870a01dc03a8c7b0d120e0c30c87431eae09841c2807700ea31ec34483831eae23dc00a8b31060e096c470426180ea1a2400a830106260c6446f886504b748847de8ff0825f31ec03b80750c32229a08dc89506262262051d1e50255026e1c28bea80ef0e141c088ab0146257c08d812f013635f42af896712da15443088076813704bc051895f013625cc455816d244623ca097c09b12e632843cc411b8146026c4b9801b03220b8c331811b0d2218644b6411b813625cc00d80a324460642051c09b12e60f1c1dc83850cbe028c08d8ac70a5e441c601411b8146026c4b980150b0a3bb2051c09b12e6197c1c280150a6a1614022409b9156028c04d811b11b606644b686fb04860e141c086110c2e18648f8852f0a66259c32381670ac22744928411b8136028c00d896d0c2e096c30c8291031a14ca04dc0a30d060e141c18567013e06ec48e89770692026c1308259064e2fc4463811b235619b48b48f5710f20c24484411b878e0e1452d899f1e7219ac4a484351279026e04f891d037625dc1a4867d014622ac16c867304860e1400d801511b601dc0cc91110de62424316827b066e25b44d082670ada059c8d581b112ce4dac2b0809b0f2a4fc2051c8ab05b219cc341824312be158c28088db0332145c2b3809f00ee06ec48e897706921bdc888849f121209ec19b864f04ce0c9c7f784ad111e2524051843d0e960aac21a88590eda1dec49e811b27e22dec252812f02da271a28bc8ab0a02236c0cc895f0ac6145a280c8ab0a02066c4b385f112d914064af88ab0d06158c28085178df6494c416877b05b2090c0e0450192be22ac1c2801b0702027c0dd891d12ee098412c85f70b26231c0c78994848b0094122448793c6121a11ec217047912ce07e919489170d242ba433d887e2d02050c33d014111de30889b4889746c4234439f80660e7a1f7c31715a50de61ab943c867308c4a0e4177803e05da185c6ff0d350ba639a923885b7197457b403787ca00da16bc34926ad01d6358807485a3133422542cb850250ca01dc03b241909e60138f46848b0844773423f805246b211ec01f238507960eb93728387140489a4197a84e168a0bbc2172779050e99d928481bf08140bb409da81a3c9203bc075013e24744b682690c1e31ea03ac567002a0e0403b80750286037c0f28327156608fc1738fa9013a183c191409d80ea159c0a180df03ca01dc193823f05ce0de40cb911103861c2447f809d1179070e2b3814301be01d4193807703ca08fc1738fa90cb6241a0cbc0750ace050c06f832700ee149a06fc07500ee08f411f82e709f2065c1338fa901be0d1c5db4197847a01d403b823f032e0e041d4852b0ab629d40dd807107de472c4b088c90b66070c5ba423f847a065c00a8381240e0ea211ec1bb12e201d403b834906ea06ec4b8807505ba23bc18390f51209070e0078cca832f24ac0a1807500ee159c3cc8ab31829050e03a82e900ee06ec1ba8349068642fc47a83071215050647588a3112a05bc448409d83c62342043c1990336235203ac5410ace027c03b891b0e12244c27c809f0ace246c384891300ea238416882790376247c25684b31222220c5c780a3013e246c3398567162e06ec48f838507061aac7ab911116da17942f78c0d06520cf40ce82ab0ff645bc21a89150cd6243a03ac1bb013e247c2b38385070642fc48d8709122601d40438f571661021e04f8077217e246c2b38709122601d41e283b90cde021a03ac09f0376247c03a890f1236147462e40758706023c245807480ef027c04e814100ee244c48c8143028f0bbc486858b0d29050e48c884b028611044874143828e243203bc1bb013e050448f809d0a3a244403b8661121e05340a140778282027c04e8661121e0f141dc801910ce126c23b90bf11c2025c03b8d4e828710dc4254141813a06ec0a082b706920d0c2ba890b0cc6) (ReplayFast.packedGroup 6 0x463c1134075811201dc1e383bf00ea069c4b688ef060e067412589050236235a0cec089114d046e1a190f5046e294411d4075811201dc00a80751156225408d831f060e105208dc089023601d6148807512d5021e11d808680eb0aec03b8291053a01d44b6819d0ab64944416877b05b2022400a81c10ae2066c4b14327905a259c3bd8a7c80eb1bec58b832700ea095c1a4851d129212ac21e88588957054477e441590be225c1a184150081122e01190d0853b022403b83c70772006c2ec81910539111608b84aa8237046c455443b9236044c44643098112310a15dc08918f50a4604482910553197c00a8045008216144c44291811201dc1e383b9003617640c88291053b0a7411582a90282393a14ec0770112006c0c883c70772176497a42918112006c0c883c70772176403b82230112006c0c883c70772176402a82a90282397c02f8d0283bf0f1c00a83bf00320e0452888330bf5069e45382551231022603b81a70342146c044412f9f2e10c2044c29d025e02240ef848b062e246213dc55b17c1077e0ef8291025e02240c3843a83bf09ec14e82910b5e04bc0d381a1011201dc1e38385002a0aec11582a9133e14cc2c4862b03be010c1848345084e0dc2184c5af0456122c10682131ae10aee14885af00ee4c4a15bc345061109ee14e82910b5e04bc0d381a1011201dc1c28283055a18cc0f08537055208ac13d83b900a60adc15682bb070600541c083710612053c021842d0b2205ca14ec29101120a741e3838505520624336899e853b0a442d780770772061497d912304550a4604483c707720a742ec85df05220b7c8904291877202241e3829d025e01d422285d905221d0487a827a891722d418988b0853b0a7403b8223091509ee13d8b94888b0a740978075034e06840448077078e0ee41c28383002a0efc172834503c211146538b7500a60154184837100863f8c79b814f0b22162411c841325f61cfc5c886e1203911160d381a100ee0b940f0834501120f1c1dc80150bb2177c2c480430612088214ec3b901120f1c14e81870bbe015403b8b74853b02240978445078e0ee42ec8077053912b633d867d0e810a7614e848b877201545ba44459f26069a21dc2a9053b061414e443792d610c64b1855d12b50a462c38290834f02241e383bf034e17fc0d28385070215542be892a834f022446b83f100ee069c044807712c624ac1e383b9070208bc6c38d850a7a363c2c485d912b6364428a81d71ae10fd61178d88834f36f41dc8d9300c2017c0d3918f19990fc61c2838117610d0646b824d123104be4b68089825e0224497433f9226044c443433d96ca0cf4221844112a50cf6429833d10ad04ee19f88510276213a19fc33f027610ec49a433f928211044994173867e05cc4a08445128d0cfe42988570872214219bc3c507060efc1c08429085a02cc25e4331834208e2196c383070202cc21841bb878a0efc09084bc833b195432488f082e710f421d8952827710dc2198852811302241c083a9027606cc03b868f033a17942f38172833b0054021813b033a01dc1c283811f32022448686d9078e0efc17581bb065a18146c9432d85d6467418988e3030a0c5c45b41bb84a6093445b88cf233a0614622419d9f2604bc00a8077011204ec36c82e500860e141c08f9903660f1c1df86050c3e0cc477f80750e721a6437d82310d1e24b4467819d0bce06ec41f87f922de249c196852d09150cc609782e5057a0cb603b801500860f1400c8371082a051407143098772105402941bb8bce0cfa09dc089070204ec1d48930827702241c083a900ea1c9438f801500860e044968925087e24842d58bb8825f022498e409b813604e409d89128137212c09e8852811302240dd80750c2604bc2c782e500ee026c03a8613002a0c24194ceed04550c261a183710772005463a41bb8b1e24ba097c58f125e06ec309812f0b1e01dc111818511f20c1c47141bb811201d40dd8f8512ed04be03b8c6f0b1e026e1dc8055002a2dd47768797116d02262c180770772027c309860d03ae022402a8823117e22d411d83b900aa22bca318b750a2a026a044c089191e01dc126812e84b725cc549895e825f027c306858f02e5022664781d7013e183430986fb0b0616342c7855b036601dc347892f125a249c33b812f05aa13f43438827105e1eac184813d026604dc09c8925110a21a4426872516f6096c044892112461a641f88c1f0ea10c6673485151ced0c2616a82e315160cb480c88ce85c70b541b087a910521a1c324864b12bd0b367bc836084b70e0c1c08eac82e708ec467409b849a35c203bc07702e609a404f861900ee07440b980770772099402a809b0a09027e04f80751239095e03a81bb12ed026e1dc807702e6099402a801504d20e141c08f9903664c74021809b04ae32bc30b870c84af026c1e383b90bc2301412b83290acd026e1e383b90136178412b809f028d095e49393490c221a3c3e28bc882e705cc1c0838500ee096c2ad8f97078e0ee41df8963059a25ac14885d912b6143428881d11cb21f1429e8d031cce095c02a4291878e0ee41c2809b0cbe061c14842cd92da0e041c2807704b6156c7cb8963078e0ee42ae895b03a20b320b9c381070a01dc12d855b1f2e0f1c1dc81d112da258c0b9896b0aba256c166c5330a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c09ad1610081027e03a80711f02100400c809300e7030c01c4071835a030420080750772006404f80530b2a025c0398135033a287c3998071081606cc00d8144833b04d42008019013e025c1dc8053134905167bd818d02d221840ff8cfc826b04d40d68073018206cc1c180150702011402080c51f6210b463e8952826b01d403987330802027c0d68595018206cc1e28383002a0efc1c08041028a031421684b91f8d01ce2008019013e025c0d6859510ea01cc4a884731a9d027e0d68075013e067400c8135037e0b9c0a5860306ea14ac1a189b6837f03040d98c42826b03040d9801500820b9c0a5860306ea0d2409a419d80ea06b404f819c826b2edc09a409f8e66027a0cec019080202540a582e7078a2f9a09ac349068a0af40d683850702235c4458c2712e2254409a8559033a38ec12441ad880201d41e280190e6a06b40a78251204e2f9a0d6c40100ea00640d68f81037e024c15f8038835b03040d98401002a006404b804100ea1cd41738151035905a60d9801b031a0e140a086650a6e171447781691185094603a8735029e123c1748baf0229077e1678793037906fe7c08735003245a478b8151012505ae1c2838317ee0bb433f811b0cca3d6a098c44310b610d4908894a82370e141c081df0aa103061e38385077e0e0406086fb023604c40b581bf04ba17fc0ee8f96837f309c802416b80ea0b5c1f882510662235c0df84010df605ac12886830772096c0298fa306ee052c19e425b87e201d412d88c3044e174c218822103ae374a12dc2471b25094603a826304ba230c62888d703c624120dfc971033b179c4b1416b80ea49044b541318182046c00c83c504d21bec1728598823701d41c28383026222b433e86a102d6228445382310c8a197408d416b826222b41a480c10df600540208151239104c645380c10df601d409888a102d622a436c819d02a2110c423419d80ea005400c804105ce274c5068c1d068e029c2d0416b98b2226a098c7031152229c64382da823710fc45440c99492088a060c0750ace1ccc39a809f8e5e254421f896a811346f4611408785ca310a03bc255027a388a03ac089002a011403a8381189a01d40448015008a0e0453a8087011200540209211128e22a40608131013e01d400d838312ba157c03b81670322208408d893b037a10cc3ba89530fea20e439e872523b6246c4ba8421245501de06084fd0112021c454855f0262194400a80412422251c33b8075008a027c0648077033a06fc0b58223118906fe1c08e4f037a391c635877f083e1acc314419d8112021c4548075002a011404f80c9008201dc128824b04aa231446c891b056e08aa08dc08900ee092c12a88d912360d140ce8a868183021c03a8089002a011404f8291019201dc00d88a512ca1ce4154858b122e25649118255023606444c8408780ea022400a8045013e0a44020921102621bec3248087018206fc133825a85230e042bb83a884cf0b640cd856113c2070212dc94f0872250a0dfc087011200540209211037d03060438089002a010490880c1037f227c21c88a081930e0430983a88183095416c80870262192404f86fb01120054020804500ea01dc12d82bb0ab615dc2c09251105a1dec128824b0182253c4a6830922f205b41a28167019223a2060c09f0df604c432482bb0ab64944416877b0112005402280750b0215dc30980870082096c16c80770496099c0cd81bf02ce0a4415b80c1044a22fa060c167013e01d4393868302621bec03b816d0182089c458429182ce088c45742678262027c14888d484b7021c044801500824844476425788722442043c1310c92022400a80412422027c37d804500ea0e0439e872514ea0ea42ad860d0aee021c12b82d924a220b43bd82551222245448b917902da23842528435121d095e04480771132093411d8892810f04c404f86fb0112021c44c88ad066a0b8c09b813310be21f418080d3112d021e0988649013e1bec03b82d924a220b43bd8087038104c604f86fb011200540228075070222ac09887370e7a25cc48e83a914ea0b6412a855b0aee0c9c12d413181120054020838312aa04c40639211129210e4219897318d224f2098c9550112027c00a804100ea04c438f8973242210e44a4413192aa04c448e813d011222ac12a8077078a0efc4bb8267066e12dc712413181120054020807705ce04c41b88955013e01d4393897704ce02244558077078a0efc1a2834711b612f41258d8c8263022400a81310081027e0448015008201dc04f82e704ad0c26468873d11990a4637d807500ee0ee42f8891711821c9c39c896912ca1924928882710720c2c44482910676240c0698a048523127c251832d1285099e24f84a70946223c19689488183088c45e88c51192494c41388390616030443f411b823611d46d0411b8a22145474240c1868e006416e8f55052e0dc4987866f0182024a03ac07501120e0c00a80411042022400a811b2422010208dd34f011201d491182810522027c25683850706198c32286fb02360f1c1e288a7128a24e421989510e42099a14ec43512890a4603a8089033a0a4212bcfb504ad0a4603a82dd00ee0dc415f80390611067600a8041018a00e208dc089114e01d404481a705ba01dc1e383b904a2092c46188d722420d141b885d90772) (ReplayFast.packedGroup 6 0x3fdc352808f0e8a197417f82fb018221d2065c33710d604ea047c075048611a40df856700e21d1432e891311fe0bec47482ff10de458404783370275028e03a8077048611a40df8567013e1a8479f80cb014624e2065c07500ee090c2348c470cd206fc2b3809f0d423cfc1e283bf0032187406584b903c60454908809483c70f141df84b900e248440ac40cb8c3a01dc1218469037e159c03a8071275e027c3508f3f0196056487a87a2819701d41218469188e19a403883c50032045492d809523ca032c1a78eaf215d028e03a8077048611a46238669037e159c03893af013e1a8479f835503c609441218469002a028c09f91848147028c08a41e383c601d403b824308d2311c33481bf0ace027c3508f3f0e2e006425a824901a6048408a80950552324a124c019012e09240908a1e849321dc21a886c83c701d403b824308d206fc2b38071013e1a8479f87171226246c21f890e837f01c403a8c610492099a04fc07100ea4ebc524407780e2027c03b8918837701c403a8341216e241203bc07104c6159c04f93af00ea01dc19c8a48826b01d433488ee818323bc8b0808f10aa110449c4077844e01c41318567013e01dc1288075066200f40608669188e1d1408089f88183027c461830f11dd027e131856700ee094403a838507021cac38c81e3013e03047cc813505ae0504435833c828306fc1544135825a01c403a866922c23d4c04781590312034c0a081350376241c4808903059b0b54166826883770bf45be82ed1189050619a832f121504d612983091189030603a8251002a04d404f8075070a006c0c680c10282199417240c184a201dc131809f0182006c0c6856700ea1c64395807107060c2c0dd86c505d2034c0ac8ed7065a25fc17186bc865b231445c843511750c2e131856700ea00541c082e91406184c19142e984a201dc00a87a300810b962e28536813f3dc403a408f811e027a0f1c0751ee2098c2b38075070a005417281e30b8a14bc2c185810089078e11882630ace01d40f180891491078e131856705ca01c445a807704a201d400d8a0311ee208c0c7819303c64584466943f034208da172c071116a01d400d86650cd21b1448a88e103261af44bf816f05c7083467a426380e201d400d86fb04c6204c3508f6b04ce3dec8b28f8d03260aec48a88b511c223340b7824703fe33d215dc2bb0e1e0b5e478830f11890aee45e830f11d1099e66d891884c71bec03880750cba098c7c58f5918c1098e03a86fb00e2098c0d382e51ef6099a131c0750cba00f4623826284cf01c4527889884c701d432e807104b61bec00a826304ce0102131c65d070a0e0c01e86450d4a1bec367830b1ef648845e9830f170622ca03bc07100ea0aec13186fb05ae08c4623881300ee3eac04d407780ea1bec16b80710462311c409830b1f160b8c63c857f05d2136c03b42e980ea253417282e886173e2c00d8f7b22ed0ba670b816d244223a2172c24d04aa177444942e380ea3e2c0388015028f051c02042d780e201d416b8c4718c10b5e01e8c2118ca328c1af84e284c7159c171807504c608c439582d705ca3dc4462426385c6159c174830b04c60cb4193433184a6230a196c30b00ea04f417288c2864f01c448c430b807a30844e6426380e2159c9d7826300e90ba603a89530e562542173c02324250b8e12882bb0522159c1718c6500e21a0c03a8c470e8a0b9c1c2838305ca0ba418588b30d4a150c322430b822a01d45c19161011e0c2642482ed888622e2174c2bb0522159c1718c6500e21a0c03a8c471ee21d12173c0750ace01c41728f7111690b961728c6319d6292410b8e2685cb07d45f48a49041a35aa148c68300e201d44098291188e1c3c46e42e380ea0944038809b037e1a0c15442db85f623fa16bc071123604f44a942cf867a0aa65b2921105510aee03a86690cba199c1288019022a02545b2921105520ade4a98433128d0aa621f8c7c852301c403a8813188e08c44a842698c961574343426780e201d42b382671026237462342679f5601d212dc67b0cfa204a038c07104a301d41e28019233d092632e8c46835b270449f419d80ea05161c189a8818321ac03a408787063252038c075070600640d68145048603042348071091e0ba41288baf04d245a48e48a5d012901c60a28243018211a404381ad00ea01c400a8935092206fc3698baf04d23ebc1ba40c1810e01d403883830181051604381ad00ea01c41c1837701831cd40ce8934810f06b403a80710182021c0a28376810f021c060807100ea05163998144810f01d40d68249048611a4133826904b6021c1ba4269878e0f141dc8385077e0b041a183471fce496a133c0c100ea01c4134826706ca0d243698491127d09a612d808684cf03040d6807500e20e0c1ba871d033a24fa060c0750706067403a807104ce03042b3426780e201d4399893884b7130c0d6807500e206fc12d83c50032180c60491c8837f022c0df42639492089a124c0750706098c7978a5d049105164b8871d0289092626181ad00ea01c41244263898606b40388075037e0926124825b8e5e2d92124c0710a5624e20d6c1ad00e906fe333809e835b052c0a7838324820cf40cec667092210420a2c93912e21a8455b40c18e06490449d409f8706124420c4071818206cc00a807100ea)) (q (ReplayFast.packedGroup 6 0x199418788c305f624140dd90b70c020fc401e40a3811e01dc03a87311079027e03a80770e621c6c08d855b011e25c419a867f05aa1bec038838507060e0414086690c8a1a5c35286c1120a027c413882f10721eac36e809b0bca2f541a0409f8d0e1934794893881370d8417f813910ea458442a403d8036064433f807700ea1cc40388273007a032204ac1a728a20cc2047c07100ea01dc398891880ef01c403a808f012a159c04d872b123601c404780950ace01d403b86c10d8e244c1c28383046219143408256812b01c40478075013608c404a88131236311c33382ce812b01d432e80948137023c193409580e2023c148891b0df6025403a8015157231847c58146812b023c03b807100ea0f1c1dc8385077e1b2436585670522096c48d8fe717da08c423487f3034d023e03b807100ea0f1c1e283b9070a0e0c1df808f0df6096c1ad84691fce025402984950cce311c32288130d4a42fc18d809f044d025603b810b070a0f1c03b8071011e096c1df83b900ea0d6c2348fe7037e1bec00d80950136028c5b888130d423db491840a380ea006c00a8f8b180206448b092071035026e04a8385078e01dc038808f04b60efc1dc807506b611a47f386fb070608ac04d82bb170a197455c864517a61a940544095870a0f1c03b8071011e096c1df83b900ea0d6c2348fe7037e1bec04a809b013e204c051826505ae2e1487a870f11fd028e03a916500e23c6a04fc385078e01dc038808f04b60efc1dc807506ba0d6c2348fe7037e0e0c32e8ab90c8a2f4c35282fb1902030204dd22116e102561c283c700ee01c4047825b077e0ee403a835b08d23f9c0df86fb003602544068c47186a204a04ac385078e01dc038808f04b60efc1dc807506b611a47f381bf0df6006c1328f8b026e2dc43328192811f01dc03a83850706159c36386c1011e0ce43228095092219ec340809b013e0c44473843911e1027e43b843910d9026e474831110dd02562b380950cf61a0415482b716c9025604a809b0d024a9a04dc07500ee1b04363838507060ce43224095811e01dc03a86c70706006424886ec811f01d403b86c10d8e0e141c182810c8a1a0415a867b242a05cc1e283b922c23bd203bc075077201dc029808f050219a48b08c470195023e03a83b900ee0154038808f0136247c33e809f012a028c88685cd04ce159c52486e3007a04d611d8340814701c40478075077201dc029809b123e027c48d86a1027502561c18381085201c404783b900ee01d4029809b123e1a8405180951225028e038808f00ea0ee403b8c8900a9027e350865d2155026e36c8071011e244c19b8911013610e448d409b80e201d41dc807700aa2aec48c409580ea01c455580a2811f01d41dc807700aa014c04788e9013e159c04d80951576254c09a813b95560b3a09ac08f00ea0924474409585b6027c2b3809b00ea01c435280951fed027e03a83b900ee015437d8f7b12a1023e03a83b900ee015404786fb0e0e1c3c7bd8971245a25aa047c0750ace026c04786a10e321b5409a809505f601d41dc807700a6159c04d86a115561c5c1678906812b01d438c8071069e4c12047c0750196159c04d8095011d026e03a83b900ee01542e68339013d025603a86a5283601d41dc807700aa014c55d80950282324204ac0750d4a04ea047c075077201dc02980710daa197404788f105f6241c06981030875023e03a865d077201dc0a0805280ef01dc03a808f012a026c32e816f027a159a0b7c1b300e201d437d881322ca3dec135409b812a023c118807700ea311c09e809b00e2159c3468812827b18641514095811e08c403b807100ea00541c08095188e04dc44c8c790ace18641914137846201d46238071070a0e04132825f1f163e644098a2d0ace185c30c852f03a204dc45f88c5115e2304464855d0bce0aac7694137945a19643e2897d12c2256446985e71a7634fc28f8d04812b023c03b807100ea0e1400d83810cca19743348095122a226447082651f3222d40c9891702de30b46be861901371854369409580ea19a432e866701360254472843f11e1025600a8137027a01040478077002a01d4334866700320254315823100e2045482a81cb20ae056209ec0750cce00643348137012a026c09e865d0cca023c03b80710036078c0ad826503260b5c38785670c2e269423686d683c70c4442f4137813601d432e8667011e01dc09b88a9087e227209bc0750cd21974333826505520b5a054c30f1165026e0388075122602a40f1809b026e21bc069916111fe23a403882fb1225078e047807700ea078c47480c10cce197465a40c180e2244c1188075070a0e0c6238957066a030432282498d4a0b6a0f1c08f046201dc03880750cd2311c0f186170c2a159c40d881283c7023c03a866900e2244c03b86d30462311c4ab833504860e141c086fb0c221864395852f0aa2254c4a682cd129d03064898243070a19fc33d825b129e254c2b382d50c2e18641b0852f0f5225344148268815301c4047807718da0cfc03a86a500e2244c00d815702b24584474830f117a09947bd85cd0152064430c8a791299028e4888433121d023e038891900ee028c1218469037e159c038809f00ea3fdc352808f018204ee19b886b11fa10cc47d40c180ee028c1218469037e159c038809f00ea) (ReplayFast.packedGroup 6 0x264823433f87760edc377812509810cf69cb8d7a8677369419cc8311b390cde6bc93971b350cd626c84050b610cc635d847925a90c261f38308865f3a649cb8e64865b1844770432ba1ea4e82193c013005e273c0c6430b820e01a487e905d221e0bcc824917f02ba0072184c4630b5a09ea172c6bb0b6a0b9217fc35906ba3652176c77128210ba616e82968163009410280b085cb1aec7f542e380d20a668878298816303bc0584003851a101c05e800285b703dc31342d7804e37aa16ac0f7266649a2169c205051a1ae4195413982723582167cf9d0d6e419a043c59b07ae143c04382151dc90b367898b18802b005459642cb802a260215dc015091902b600a80ac857300544fb40b5802a02d215bc01514390ab600a941e8557005493642a9802a439a151c015059500ee00a803a830700540c1429d802a17d214cc01521f50a4600a9130850700547844281802a3b7213dc015079509a600a8ed4803b005400e42678dd61aba131c59d25d2400c7724261983638f212fc1fb214908767db927c8273357c09c821d00b61f1400a821b03a2097c305826f04ea30640ff823520ea0f34a18845f22b6428c536837513d21b0c628828701d1097e007855b03a2086c6b693d7005640c480685090f7a1ec493e425b83fe38fa12bd153233d06ee0f9822f0b3e2042039c1d1043614a4a1492a300e641ea0d7c1d104361854294914704de18e477941399abe06bc0dd81391972356c00789a5037f03e40df425184224e22124d1e9154506ee6af81bb035e08746ad8c21001e156c05b87b90eba306486f80eb08be3fa488783a92346292a10ec1391971078e00a915a8377357c0d781bb1ab6003c0efcc11037f1444108848a837704e46748cef00520f5c0d8c40522fa47f20d7c139035106b628892b483530a9465c41a7897e286a0b7c029028d04e60b78d61221a35ac0d383cf1e4e04e20d3cd65221a06846b5416f82de35820d2cf4f14f905be80d8d5f02de35ac6b281a187ae067650d84bf0fa247f20b9d2f120f505be80d8d5d1e6a0f4402980eb02de359400a8f351ab600a41e88d5d1826305c1f991231ada350c873840b0276359a09cc1391ab505be1028d5a82d71144263847c82d300a451f4147880a13648c541458f961e0c902414187fa478a09ec7df0eca000a09dc451098e462a09cd3971abd04de0fc9410826b11648a7413182be07f42ce912d25d104be35d85b910164d8a08dc0fd0816277a089c1a50ae63d92065c765221503263378f72818319ac81940b1851a442c9c84083802a01a487e80e3221e04ac4f480a70162435c14c809080fb01f473584091be901f620284071be1000e041800300f902a61e692c681470b7c0c48c4a813f319c11c405b8ade017402d8d88813700540d481af0039025600a835322e1007e00f9386811f0dfc2289052810f200c40384bf0f761f643e890d3208a01de21c83ec80eb06842ff40718566407a01ec2b505820dca00dc4e509b6396a00cd1291e664ae200ac01900ee006c03a8c59002a4a94021401b811e006c496808f010e00f42b3870500e204c449f4071811e006c00c8231007a01dc03a8c4722c6248421a8922803701dc00c803d00ea0e041d48015240e274c90880870ace025400d807105a61c1443b82ff062a241c63f818a80e301dc00c803d00ea0e041d48015240e274c043856701361c14098401b803601c204dc63d10ed01c603a80190462311c33480771dc600f41c083a9002a481c4e9808710ba0c44440401b810e01d400c838100ee0ea42c78231188e20343348577002a006c8b281b10cfa0ee401e920713a6014c0388113084e0d3c925831a812b01dc00c803d00ea0e041d48015240e274c043856712761c140d6408780e2006403b821d123601d400a8095240e48444888435010d025698e80711219021e0a2890e803301c448c8075010e02544b5809b0ab600f42b38071002a00641c0870512e2311c15682b908d220cc12181a70662315421b409b8ab60e141c086330cca04bc0b54095810e156c01e807700ea00549528b570085021e038891900ee00f42b3808712d61c144b8808f1272147414e408f833a01da043c08711de00f403b807100ea1984952893910aa023c4ad892b0836069c453816d03bd023e03a8077254a215401e86611272197433d808711de01c41c283831f22069c453846903be19140b381690ba6296a043c03d0ace01dc0388075050219a4623891912e21c149ed896a807b01d403b87310e5a00f4051866901820254047809f05aa1bec0548335010e0d8404d80c8818314ec1c2855b17ea10dc0c48534810f1ea4414808f013e0b5403a80770e621bec343864d010d0256051808f00ea01dc3988071012902a603b80750e361cc44b840a380ee01d438d873112e201d403b8731014601c412183bf078e1c6c01e853b0bf604d2051c0a3018202a2064c261120903060478335013e0b5403b80750e621bec1c0890504c20d843d4882904f62e62054c07700ea1cc447740a3811e01dc03a873105f623ba04fc07700ea1cb4398896a807b01dc03a872d0e6225ac047807700ea1c6c39886fb070a0e044b1897102360cd42ad809f11de2e644138839014600f414182b9120a156434f924c807b01d403b873111de1c6c33f808f078e0e141c183bf0c8a))) (q (q (ReplayFast.packedGroup 6 0x1a48f5910f20ba05ca1bcc0771e6a0a3c19d9463079a169414192e5198d0cee03b800b071e02740e882b4851f01dc79a841928c633141eb808d26aa32da0ecc40b08f501e607f90df1e2a420a03bc00b00ee01e4063838f075201240b8c1d905a9032e1468b21048a032c3ab4079801601dc88683790a0a0a3c9b3833b07ae0e3c0fd838501f22c84146815f0eb61d4c3ab8755048a1dc43dd87650f9605c42af83ed072a001c040844100f10e160fd8d490a224ad43218d4f03660ac4008832286f3330c6cc8db9037f35dc0df8d4c851f32ec65b828f197d0cee6b993251a890ac61e6829c8277009c20590b10f6a3c4c58c8d07106204ec67f429d820a0e12147c511051a07e490b4077a3261794005828f28c60a741eb8cc9197632f40db80b70a2208143db87af0f66444c3a687bb0f9a00242b5807707250a76a31805f1b1e35c405b87b90f661d743e685110422437c95a80eb1b16117c1dc90d5161636520f2ccc9197632f40f28cb6851f518c005828f053a342c67d8bdd1a490a766dc8d891aee36d410581ac851f002ca31838f051e031c08783a90092421c81b90ca851f330c0118db91b1235dc6a681b7040a14445ce423f8a22122a0f2c1b7040a0a3411f41c18bb6454c89c402d8e0a2842005c607001614a40eb9119064a00b410d828f228e09bc11a8072805b002c79a838f005a12f2078c9a7016301f44f6402d8016075c3038529064a446429185a5058e02340058f352232075c3038529064a518c2d28523058e00b42398cb7198a0f5c9aa402d9e6a44640eb86070a520c94a3185a50a460b1c016805f1a8e0ab46c5911509b203ec71f87b503de3c4c9e791d0805b07946c48d4d1b6a07d471f400b871e16940588243221a11a4158800b0272017465d8be5197e00a401684e701e2331420283890f6e1ed43c48f130203101401480f70c4e420c8c58997198e0ecc7ed822d27f903c60ee845f03c63fa4084910f13d202fe879812a805b0ac4058910d071e002c09c805d197e269401689a5198a03c42058cbb051a12aa016d10d197e078c2688cc680170ac4058824308d244340ee8607071e002c65f8c2b1ae607fc010802d018e3f0c0088fd920e24a0c8a4810107ee49646ce92d30122056c1e6845f0842369485f8489053a4f341bc8b4e805b443465f8c2b048611a46a480f9009e1d6478984ad1b36101c8708b190675002e09683d7221a090c2ad85e5001e32ec5f280630052057c3b081f90ff21de40058cb7229204041fb8cc708be13f2005c029051a445478687b70f5e1dc43dd8171104a0e54016800b017e0702158c0b1221a1252058c607071e169415883d12326406c891828300aa07bc058813900c236146c58d8d222e351a058c5a507a20a0c8c98d771ac636646c48db71a9a36d41ac8eeb08160a3405842b1871e518c25e82b1082232f46b88d8b0a8a351c0639149102e11146c64411a8c61404158838f097a46ec044805f198a104428b8cb6882332ec01480c700d24a0c8a4810121ae1044663846709f9145e02f840b216203f43da87b31e261f3458c8ccf106245646634501a8c60ac41c784bd198635dc6c48db5040e38fc6a680c72292205c2228db689c72ce404042b1871e12f4a3191bb01121794082845f03c6290415884e3197a0ee401184b509fb47ac941910f0802403c1c48fc30f5e00ac97c44e380be32ec6638ccf161600a497287cb196e1ec489542b1871e12f4082845f23d602248dd81e3085e518c5208607198636246db84211aee081c6df810508be47ac9c4835b1a9a031c034910f05aa0244158936b169512f625090250973018409c44b7805206c225ac05f1ae209446a342c7879a041422f82c70bb1023606392830202205c08f808c83cb446408281e4895b181c0ee904b079a041422f838523d6004400b905503ba4d849f48842834b069441244ab817a09e21fbc0690202181c0ee80c72506412c1fb438d8152460c3d884010a120e32169c0fd06b61ae480387a505a5129e2058d4c892b156c24a44a587ce119489990f524b9128e213903c892b330c0078d98891b1b8439f4479805210148114475879a0a7c33786cb0935015e08583cd00ad037e78580de83cb117c0b383cd0b4a181c29185290bb20794163c6cb0d864f848cf41e58cfe0b1c160867b18e6079450042d580d2040486540b185aa1f8c3ef86b10ee21d9454f8509016111ce8c98cc288db121c0a94463a1ea44ca21fc50916260e2c0148d7c88771a8438d86d0887301a400e44378bfe3e1c11b443383e639c2218c1f3197910b60f98d88856b031c8c0409d8436074404e8323056a436220dc0f92791103e2079100865b08d41198801260a43fa09ac4050a1a0e1a091c3fb06de4ebc09a87ad2616048c34593e90f0e152419644198436182c2d2809d03a218ac31a8b91227e1b44150441589ca34c21fec5a726510fce9e88cde8137026c41943f1998e331409a8cce870304141c043cba2d644fa1e3c70f15bd0f160878487163901961798064877f02b409543b99b1a078c6c942ad880a362a0b2c16505590e1622f908e87073eb47f04381a12213b40909173015e43d425d43758206425219ac3b306690d8603780e8861316740fe8ee4837714f40dd428589de0c241b7861105090d3e2708138868340c41914099818e) (ReplayFast.packedGroup 6 0x9869a3860081170f9412b86ef0115095e1aa83510c0101d65c88a8906da3f4476f8074830742ec071412982020744093c21b0c1609d206dc6e309de1d12053cbc3177e1c145a840978c1608d489986e51ed1022e1f285fb07361302009c1010832004a036d3c119ce03f46984013814e119415483e50b4a182c5c8824308d204040098115011614b42e88b150dd21abc04b806d01b627e47b98a3b0e8213ea04bc101014e04a41f285a50c162e44009811508ca090c234808b162a1ba4528826d0c02086c13a8333278d022e10d860b0256095c03640138202029c09483e50b4a182c5c8824308d201a4836812703060404121846907ca16943058b91014e04a4034906d024e09b4283821b08ca025c0c6801308f2022c02041c1888229dc1f78ae106062c0a04bc06904c22c547948096824f01a410d92a3024d04a6305823502521292093c1270381029e0808419014d0c764f289b3062e2752136c1cf21da0a020c4c18904da2bd41878b5484db0c7418b8adc831329cc5508313150501b62d2860b1722086c00b806d00de06340c991e3039e07149f48b10814f182c08084a1022a029c0c482578436176c0959215039e42f20c4c21b0a5a06247b982748257095c2ed40a7894204541f285a50c162e4412184690202086c28381d123ce06341368195002e14b485d80e313d21e1c0958413014e13d4349881e89430f942d2860b1722090c2348101043601a483681d104da128414984e289430f94080821b03a209b4019843900d241b42d2860b1722090c23484a108f109b6305823504d9128608081d10a0e090c23483e50b4a182c5c8821b032a14b485d82950066022c7f84479a39a4794800444186ae2b6c53b429580d2512404b426da2660d2413641839ec2060a130c069052a0a4c85d910f233e43b40c185da83db07b413040df8a22037a0efd0f5245e0be20ecc28d1a8d0166083805882df03f40ec411da176438a080c441163e04046da81011aee05bc08e80f707a211042d2905b089e11e40ef4385a04a128208ec11d088220dc0cc81df020235dc1c281011985077e0808d9882df040408e8e2903be05ba06fc0df20c5077e080811d221a388470d8441106e2f7471a416f823a04046768e311c52110441b8e35035a386a080c441163e047422088370202077c25e85a507a2416c227910d00c2014c6b88d8b01d605ba25ed10d1ab635a45ee8d5c83bf040408e910d1abe01846c2410188822c7c0ef805d198a12f422081df09c220dc6648cbb016e1ed478987b70f1204742d28061020232f20efc441097a20dc08e81de89c743cc16441df9ab632e40ef8d68897b04743ff8cbe896b27a491344ad851a03bc4e144418016369c005811d027211040308d86892b002c03b41f983f207fc67c4441823a002c6d3910d02720bb602e8cc0823b464c08e42cd9d6a3b249bc8ebc83cb102c583411d88822c7c08e8441106e330c6bb8db91b6a36640d6c2110359072e288929d161504ee0db9060823b110458f844102760794019811d039612d208ec03308e6003c08e828f9af209446a7411d806611cc2d78bf9051e07bc08e81fb1b06351435c93a701fe0eaa147ce3f035a35120f2c13b0882518c019847303ca366c6b98d491b4a03fc5908407059a1d620f2c03308e616bc5fc8831023a07bc6cd8d4921c2367209dc13b088220dc019946303ca072e063933d05aa0b7c7e1413b997e110409d83ad07b232ec6638cc5080a136401491d30d621ae423b8cce8277072c019847303f204ea0e5c837006611cc09d8029265e12dc1c48d2b19ba1edc28882ec823b182c14783e50b4a2e44019913f039620d408e806d0382513400e413b99fa334c07e813a88f703f49374473818e415416a44418016110403b4445851a03e42714441801611042ad84451981110600584731aea002c23d81fb08824e240d982b51a9511ee0058d9688e734546918cf90a22057c0fc912f1e1a06cc14682b519b111160078d96888336b43218d96871f3d942fe40779b4e330402f8d8680ab0f646d5400b80ee002c1c780551e6a110425e860b043607441378275186e0c9e0e883268883015403b8f3500160e3c09c805d097a2f94305821b03a209bc13a8327864e4f5a02ac077071e0154222844100ee002c88681991aee07e46b18cc301e608fc6cc444180aa01dc1c78441088b406c25e444180ee0e3c09c805d07ae002c8868199197632fc01491fb216510460fd906880ab01dc0058055082203b46bb8d8917ba3662208c05500ee002c88681991aee330c6cc838584224a8411f405580ee002c1c7813900c201741c280ed197a35c46c283d100aa144405b81ef0f6e057c3b893912246351a1c2c077071e04e402e800b0b4a44340cc8cc5197632fc1c7813909c202dc3da8f130f6e1e2402e810086770a1c158428f846a0d8c138407788220cec1478d8900ee3cd4a318385237602241058431a71210a60b98d4c882301dc79a841928c60a3c6da8d89288a0e121dcc45103b10e1603b828f1e6a330a147c28f00ee3cd41c2833b28c6022402f85af17f20ee41fbc1731a8d0ee62f2805f25ca0ee21c2c28f00ee3cd420c946300be362c1bcc1ff21390a3e14781e3051e0cec03b8f3506f210c465b80c7021e303c005838f198e10a41d49447151905ce08780c708be)) (q (ReplayFast.packedGroup 6 0x2c200ec1810baa174c24683e500661294840801d0282438a067c82b1f8102ae96c846280eb16bc5fc853080e30dc480492b080df171c036c3e500661294840811c806b1bf45e1401580260f9408085a50a3201d401984a500de01b408a934b002a104c34a8035242a0a6c2f0863100e205ec00e82cb054603440bf80ab02963e8c51d89ae8157104ca3180eb01561404067868501a601f4105932e81a72d1c18b8ba6819f07cc6a38e7b1cea009c35c83ab036102ae3c684fa80e31464080803300da04549a58035242a01d434a80e100dd00d603a810100661464036811526961a542098013002a01bc2d28195032600d42e590e30506119c06a84f300e205641b982bf135d00d60808193002e0654019934b04620f9425285070b4a1784957867105d6029401a8373285e264a01ac0d3006a05340c48a3b1f8d00d611883e5006612940ac84f3084a00d432282f725e102960748b0f023e4bc2036c06f0202004c01980750a32005405582a5014a05ec01982e1242a4abc4fc83e5094a033c151811f01ca1a740a9803f00da1e3418a831c814b04041709215255e18e402090bd014902ae08080150c72004c03a81950326075415280170bf2119c23284f302aa01c601f8ed7073d005603785cd0b9e08c41f28033094a040403a85190a0e005487190bb00e2104c923867080e30f9401984a50082104c3d0832080df0f94019810100ea146400985a500e204549a5806f0bb6454c055852e80df01d408080330a3201c408a934b0d2a0f94009806f030a485402080450296053427d8a431f8e465c1cd86ad0942149a037c101022a104c1f28033094a46ec9a585070b4a03740e3817904d2148c21b82cb01b2035c03786711dbe099c32240dd8202045401985a5008247040a5813f029a118c2328fc709f62d44209835b00fa2e5a038c0330a32040403885db01ba0b8490a40dd80e204040c98017025501c61f28033094a040428c80130b4a03741708185242a0a6c02080450bb218c431683bb03be01c40728257024200ec76b89ac81bb040403a801307ca09b40ea82610572175c08080330b4a0a0c13490e301ba433415242b9820205e41f28033094a16942ec83bb1f9e02c60ea82cb25e202c412b80e484db0f9401984a5020201d428c80130b4a0104022819123820584038934b0076095c13681571fca13ca0bfc3e50bde1bbc9a640e18082052c09f814d01c1033e23090f501c902962fc91e101c50056080803305c216942e7818502fe005487180410572029406e85350506433406742eb84620f9401984a50a0e118419542e183aa0b84020426186ee09b454440b183be1aac17b8a511eb902ae2d28257024245745288f9b0c0101d600983e5020216943048b9100ea00cc05881c7007e3aa405582a504c246ec7e8426180ea0f940098609020202c4175803f00663aa415280ab23e6169413086c50d7e262406d81df1f8210aca1b83f91dbe095c07442618c12176c8268fc104d102c6080807507ca16943048b910a32004c97e8071018a02c47e88039263102c600985190c1201d4080807107ca16945c880b1029a04fc13086c50d7e0d82058c10107ca1824009851900ea01c497e85070a2e00cc97e83e50b4a18245c88bad209a02c44fc83510e823f0437289ad084d02c697e83ee80e3287c08a80b1134e01c462440b1882602c2130c609175a1d1c3a189f90dca1b848e083ea80eb0f942d286090a32004c08080750d8a1afc0198041008607540e38413070a10dc1cd836704c20ccc7cd871d22650d9e0ea921500660f942d28b910a0e148c84091530326191400b83fe86671b1430485a504c2056c7cd871b226501d61f285a50c12004c08085db006601040ea81c7210209a40bc8185054a10dc29b833302b20d9c165807486671694304810103aa071c21b85370a82054c06b8333060f2c0456f830716bd15063948f930c0114de12b898e8a5f48540c9801708c5148e2d285d70a5e09a21b0c50707ca169497e90bb0c8a077c1b0441b8836338407e8d2a8a2f16945c886c50d7e42ec0ef93e281c31464209860907ca12940098101064214d495790bd01d243d40708fc7097a140428b85228a6b16942e780150a5f036482d43218462141c2d281950ce2173c85d905a862b0c8418a8b3e863b0c7418b8a130e0a285a18ec9dd13b61bf44ec406d80da0c72295c4df09a6370228ec51d16122b541868ae88a4f136c75a446387ca41b407490f503be180417b823687df0f9401984a50b4a47ac23191c125e2095c1f780e488c70f9407180e720da3e6c23143c795f20f1c57945239c2a3a9469e8e3f1d9d14764f289cb060e271228cc101011a0e120aac1552872056a28bca2b14b22a6a230c03307ca17bc78f83a4884b0f942128461074a17bc260450183e6365227ec0231c8113ee5bb8d9489c7031c99e44bd946e4b145e2870116a5129634087488943139426c8ece84a71284129824715791286534824d150911e602f8cc8888311049e98b2688831104189830715fd110656b830115b90e1600982a5870a06a60d482a500c232f221dc25717224e841f7c2f703bd0d4600a85da861f0c0c58042fd861e0bf456c42cd9a4a0b3474642a985520ccea0b8afb05f62cda154cb5d0aba2d6a130c15502a61cd421d826084db0d9c9a383492265) (q (ReplayFast.packedGroup 6 0x2f0c01a857b0bce2eea023cd131cfe4de4741403d8026474410f82770a52002c11d84fb03ae3f1c2798a4322ea42fc878934b1f86291c5a28b2900f900e61d380331656075c0238597019a4a4c76b4013802600e408890e48073004c1e6800b00e601c401c83e9007a035403680c10bb216a44c983a920220dcc064c34726f903062e0827a80db01cc00983cd00e200f406a80cf18ce002c01c8557015a176c2ef852d0b5201b486780c1081a0ea4064851d029e052c08c40d5879a0f2422e845b23c6176201cc07300e2002c00980d518ce0f34019934b06e60afc06b80410296054401c849709322bac7a183c10749035e0c3817900de17648fb850326990356633800b079a0a842ed91030bbe149485685a9019e030401983a4819f124c0a7849a80e301cc1b480710752086c0e88ef9056a431a038c21b00e60a841b180331fe212940384073814613ec009800b00e62f6c37b90af06aa4df2039c0a5001601ca051c21b1ff101b62d482f9069a0b047f4833a80273cd4005806d01aa004c05180cf09f502d6817934a8147319c00582390aae0d5c3e086831036282429685db03de01dca3184fb014606cc05a82cd1b7a0fd429e8acc816b14ac06b84790169035e1f687d10e9a1f9c2b487150a7a1ae46e340d580da004c1b4836301aa07441918c5320910356009806d0436176c005852d1412033e99a83a9170e2e2c37e8b8881570744035406d9e6a004c03680a50436002c11d81ef07d2518c27d8bdb0dee42bc35386f1057a1aa42ab827b0baa02ac0c286ad016a0d6c51a824b157902aea3180ab01a202d67408e7b26f2343a055c2a901b1029679080d4814743c4191406d8026002c2ed910300da1bdc8578355014a028c0e040a586460044074406d9ff201b45ed8d95001608ec12940139e6a002c00993351e5a029410d8fc709e600d427d40a58066002c00982a10bb6440c252934b0156074427f8373074a0d0c7e080a48157176c29685250156010400b814b0c06060a009c0130cf619f45ed8c528027002c0098073043608ec7e384f314862ca46ca40739e4201bc795881b0066064429c868d0d2a0e9431882b3085501be1db83c28027176c296801300de028c067406f8d1a3f1c2798a4300de3652009c5db0a4a0a8400582750146004c0e0834b04e101ae038907a802705f40e78ed9038a02d44bd400b8026002c03985a500d604041e69099213e01da039c06b0202427c005801300e601da069c1f108ad01b6790806c81831a0406040b183fa098a02ac3d700a902b629283fc813b282c80a409b805246ba04bc1fd276101ce04d810100d614a410d8277285230c404b806b020250a4294860703a60c9413b8f810b5e002c00989bd00e5026e0358101213e002c009812900ed01ae0808f350026002c03b81010436004c058809b0c121694069871d00d642a42fd91331f4209740c7406b81a6002c0098c2f013616bc0058013137a02c438e860901e204041b5836504361afc8f180ad209201ac2fe409b82023cd408e81e30016004c08e83cd0202026c85180768137004c058811d0d86035c37a85c5013602746338f65046e17f204ec0130162047436180d70dea171408080f102260ad404e411d8016004c03b811d07ce035c00981010b4a182c10d879d1722074420c80ad1e2e17fc7d0818c823b002c009807701ae04042d2860b0436074420c8113215206543ce8f16822704040e8821b0c16035c00580130162026c8ae8f17031a3e842fe8c2f015903c6089825d0bf9035e0808f350016004c03b80d381a6074408040d38202035c00980b101a617341a040d38b4a040406b80f101a5045640d8f8f21e20bbc02040f187a22e92069c0d3024e040206bc1010026002c06b80b10b8a04042e98ff881c343c49a540dd83aa412414840d9979e2d643858bcc81af3cd403b409b857a0d241a2838e80d7026c7d0806b218d035640d83a91e561e84a1a40b182023cd405880d380261252068c35b060d033e2798fc7031102c600981010b4a182c10d82a10bb62e4429281d104ea02b42ff8fa10aaa068c0c682c3075200e402140ad8202086c1938013906e2c7c00940aba6963f0c8634075899e1394739406d90363cac0ca401d848e01f200ac06d002a00748398e3280e3031401c91e7084d00d65df8035178101be5a88a9d049e2952036c1ed099638da00ec4d7099238c200ac4e91836134c71c401382023cd40808507002a14b403783e5002a0404296851900661294009800b0b4a01b47b9879d00e24d2c1b980ad018a054400e807525e1007629680ab006601141f28033094a00ec00e91e6815b040401983e5094a002c020817d00ea0b2c978406d802a1464009806d01a102ae4c480331e820102036c3e500661294080852d0a0e16949a5829b015a0314058813f029a01b484083bb0baa02ac01f828125e2033c75440b18202002c05880ad020214b4019934b05360f9425285070016169406991e700ea4b6421d842681a714b428385d500d902b6080803326960f94252852d0a0e002c2d28041038e05f403a80ad00da0b2c85d82810ba20b2414380d704cd02b60a98257015a4bc2068c519020200540098a1f022a034406981d502fa0ada069c41301e1034608a80330202002c02080b180ea05f41f28033094a14b428385a52176) (ReplayFast.packedGroup 6 0x6fc661401d879a002c00e81ff198503060078cc2806b029c26b80130df613dc01a809e816b40a473c4035a21a02ac05380391b6a00d41be80f70d724fb201ac00b1d7200d469340ab80723662053c0131ac600e600980390486134c37d837706b613e45a84039802600e46ae84d30df601d627c809e8073443401c80130df6002c66686db197213e426986fb00e9028e51384b516c1027e1bb82ff16a101d65e180750dee0d540998a228073028c009809f014e017402581a900461b6c1e684d30df602ac10d80391ab502ae00589ef27b1029e00987fe8147134c00986fb001613dc05186db178601d48578f8316460c045e040a38026027e005807180ba35b2023c7cf08f900b67c182af01a244842ec401d93de2ac2009c02d1b6e00b400e8013008e1b6c1fa86fb00160d6c0389237013e2d82038cad1266a2af2023c02d003a3622009c047005a007437d800b195239e40098e611fc6002c1e88eb905a63cdc7044047805a007402386db07c201c4051803d87ea167c01e920481471bec61980131aed01c602386db005a007437d84691a16004c7248071079a07ec005822104760fd44f78a6a80e3007401686fb08d2004c7248d0b1cd20df402383e11ce211441fa8eee808f00b40058dbc805b464c00e800b005a011c039807080eb2f0c99a8b5080e705148604071803a32f4005801d005a3614036d3d12182351c3e587b1251a475a023c01d0df616bc5fc80131ae2017c65d402d9b26017c666401da21a00b4661802d0016007437d824308d2004c023806d00e201d45ff8d3500e60fca03ac00b00ea2f9403993d1196d01d6603807325ca3392039c1dd014501c6036802900e234d40398d3280e300a40e58d3b16164f443e58ce10f6210fc8c1406d8df6346468f8bf30db601c40ee806d00ea028e063810f090e3f0c83881530356493a03accd7051a2bf414f829724421b2c16e8bda80e3346468f86db079a1bec68d806f0d0a2f649108f2b1e422bf4531816d17a1011e01686fb048611a40098cba805b01c432080471b6e1bec121846900260074023800b00e200b403a83cd00de1b6c6dc851117a231040af82451a9a041422f90ff221e0be203ac211001632ac763823f01f2382406391830386050c1d48033087100b600586fb048611a4009801d079a01bc0238e611cba35f436d802c80e33664023c0470ab6003c6ce800b008e007437d824308d2004c2698d731b461b6c108806d00163a741e6896f1562167c03883a7227a0fa46cb844f084209ec5da85c3020a47ac7614071a07a4e6c8ff8d49051a2bf2023c00b003a1bec12184690026011c0388d7b1b9e372c0118073a76a42ca038c02300722c2c3e587b123ae10046c093d101523512023cd9d0df60f340378da30db6011a037c6a70de23e0c9ac40479b3e1bec016c68517b23cb434a8f2b048209ca00ec02d198600b437d824308d2004c00e8e8b1d6639747e386b901fe10149ff401d805a007401a8db4807b1e2c2f5403583fe4de200ec02d0df6090c23480131d120074728402d8df6090c2348013001600b499880351a3233fc25b8d28806b00b437d824308d2004c00584d3006a1b6c01e804719fa00a40e58d2b09e62f0c036d335246e41c2023c00b0df6090c2348013005a00d436d84d30df61ae42798bc11f062f0a01ec02d197d00d668f8d051a5e00a435c8405161900b6005802d1b3a373c6e0802307b606c2016c6fb048611a4009802d004600d46bc80398396003a01ac02325c500b66b98d9b003b0084108927a80273cd401c84fb0072004c00e80c7005a1b0c365810f181e022432291e302c64fbc04c84891e9628f40aa402d803a031c00980ab007201b47c484e3052613cc1b982bf02aa48744d7401d806a004c00e8039005a314401e848f02924af201ec00b1f0602ac7c08c51079a00f4556804701922a22023d1c1053900f605a81f300e900b601a8013003a0f34055803900163e0c0518485005a485417082df00e500b6051848f005a1224a31800b007a170c03880a715be0fa4182804700de2c02038c35b0622351c2048aee807b028c247807122aa00f205acb2306062bca01ac013003a00e436180890675007600980ab0072002c11d8f83003a02d40ea8fc709e600d47c48373057e0d1c2158bc31592288c5d584a91b9e08bc6c640b58156002c7c180b50b264a6401a8f8126d2064205ac0ab00163e0c7e384f3006a3e048788191008214e40a586ad083627f200ec013015600e4005823b1f06174c7e384f308262b24556801d172d01b6009806d015702ac05a81d71e0a42fc07040b59ebe0452055c5290ba63e447c7881b0169029e15d80a280df01bc1cb93288147029c051870f0e0e2f62051c0a716c21c0c5ae4073801600cc81883e90b8609ea038d1530326005c071406f8fda0b04163406d80163e0c01a40398436002c051836303a200e4162826e807b0c6c247803d1559011e59e8b870e0a2e2a01ec3c705fa0c3a01cc36306d202aa01acfc709e6029a016ca0f005a275a009c00b002614a401a83cd0bb21a9c2d383c923a2087c037827709f6075c01c803d0b262f6c6338558807b42fc878934b0082291c90d93de806b004c8e8800b04ee08ec10f81ef007a4cd427d81d71f8e13cc01a8ac90496295201ac4f31f8e518c0238b791592))))) (q (q (q (ReplayFast.packedGroup 6 0x51400441638a1a015a0acc4fb02c6002427780c902b2518c0bc80f109de343426c84052292104c5cb417981920024a31816302b2002c6c983db274e362c0bac1ff2149058e00484ef02b2002c064805f28c626fc8a48cb7004e06c40788cc482b32dd40b18cbd02c605646a39463222a1ee43ae816d8406007a0b1cb7509f60564064805f28c632dc01391150f6e12fc0b1816d199a442465d854d00be332410693a482db017c41b91051991058e00480c900be058c09f8cc482c713ec23581590826032400484ef28c60dec26c8b9682b3452400440c98192464c064800902b245247f18ecb0da6382c7f18ebb1d22040c209945a82b30024064814589de040c8c7812122e643d451d412b89de03a6081918f08ca04840958fe4819300240648e692292342c9928df28193330c0648009028a36fc1e684ed01d1052620384051bf10516a318141a88a36d209ec3df1b4d032600480c91a1604f407c91491be504f600480c91b2a342c73b8831027a080c73c81411be6007c3ab87b3222a39a20a0cd9509de39a401184fd009e10043ad937b097e1ac4991413d9cee39c4101909d1cd1049e101812681930324661412988262b0a08ec027208103266df8b75023a00240648db5027a03e4094413d9b7a166c10784ef1b32008c774938909fa1ac409e8d4c827f13bc0909091020a04cc05781570e3a12ea09ec40126f504ce22c81212122405c095c0af273903261078dbd019241a4094d1491a99049e286848a823b20c400440c98eb612fc8cc8b74801300248c980c8822f131c1dc4115805206c46624113811a33d2064d4630192044c004800b2662333c08a8cc7099a0fb43e587b1222a32dc36484f1021e4dec9709144822b032466380090192044c0058ccd198a469c13e87c88227330c064c00901920f3408a81131b29032606481151b1a518c1ec93a71b15045602f80c8822713c407440c9801236fc064811189e203c61e680e98d92405a064c00b1b7a36d46cc8db7080a475c13e87ae8073129c6da4009801200e46c840b58066031c99e8069011a3ff47e182df033e032201cc0b5001200e480d8d8a807300e40048d8926423612067c10d018e511c02840c9874e078205ad463054a02d40048d950072033c65e820301d200cc06483a706522a42074c10508be47ac101808909e211a403b842f099a4e242108d47153205cc11540c9840602242348d8f0a1a0324245817301f2351a067c0091b1102d600480b50071032e780839c816b36246c58cbd0d7603fc05540098196406c0049462813f027c7f44009816a002406580cf021502d605a901b019502d600481a90012032c01c84fb09e2133405a4009801236ea067cfe316e9027e22f8109221e0efa004c009019601d680d82a48033166c00c40099b7e032c7f1803901d2112c044800903ae01c4661820f0f3501c62788f4b00ea3f0a004cfe319863f8c0388d77001200cc41b83a71b7a3ff42cd80cf1a99002628a802300ee0f7404f8f1109161edc3d787710f760e4c0048175063e4c42064c533019103a60658fe301d230cc6618c371b72083c286848b01f210a2074d3c50a663f8c03880c88197032c6d080cb1b8a032c07480f1021701846b540f1807203a42638451019603c4080c16f011a3552078c03901d2032c6bf802925c503a60658dba81af1144262816f011a381a04dc4c5080a00cc228820501363b141d380431ffa02e4703847b01fa0a3409e409b880a00a428881b70136474c18f918a8197035c6cd80cb007211441ec91590f963eb488f83b125a9038635d8a1b10123c4c046816b01fa352206bc0cb01ae03840308d6481c707dc07140e181ae0384065803925ca02346a740e38b3a30fc61d837d07b21434882904120fa200c013844f1e3a0c2c6a740e181ae032c01c83d91af20366266930c81af032c990803881ab12cc3f090b0819736640658db4819f102400c40cb8072032c06a854d1b72101428680cf014503569ae8d76819700e422886bb0196369a068c40522521f8405140cf9fa64d7a065c405098a028c8e993170fb503261128aa4818306dc3b940b583ee089c54e40aba2b240840b540a78842262c5d984431725028e22884c5267d027e2108da6813303e40654075806200bc7e840718412083c67d40398072363202bc40b146242c201cc0571b6e00e402f8cc71b9a3f8c6e58d9d1b82143428f8d7b26be201c3d98387216210046a8810d0132014202bc0571b1901be20284d9222a03f48d0405780ae36dc037805f1fc6331a037cdcd1b6e37046ce806f00aa0f6c41b8dce80df13641f687cb0fba3eb43d8833525a9015e6c680399b6e01846b3402d8a1a101498a8386803b01c466640158df6004c00e8039006a00b47198e7306be00541bb810b1c0a275a00ace33002a13dc04f402d8072004c37d802d09d201d201cd10d006b00746db801d198e0174016c0131ace007600986fb001600e40538035079a0074037837705fe117c08590e500ae3cbc23a80a30db600b472484ad1be5028e73084ad1c1101be00e8035079a029c01c80130df6002c03786db06ee0bfc0518d89005b1bec5b086f7215e1a9c01640a3879a1bec00589ef16c101be00580b4803b44340058039014e00d405580131b7a1b6c1ae83cd0df603042ad801d043601bc05181171fd2) (ReplayFast.packedGroup 6 0x2bc201fc6b90df64efca2d8fa309b62e6a01dc0c7021a033c903858f0b1600440179047219602447cf82dd169a25e421e8b62803304ec00c803b1d763b2c369808d0826382c081945a807700646da80370276153401d80d702563afa01dc009006e183409d823b03ae023420980390d7600ec2c08103231e01041dd803e80831cf4399847104962b1201fc0410e62467c0ad91c1019a485201dd01102b100666df803702760024306803b007200fc00c4041958a09345a4403f8276002401b860d007605046dd8a211cc24d946f4403b8c1a031c08692070022024c200803b00333adc75c80191cb500ee086805103de36ec5108d76806f04ec00481290c3e026c06f80371d6e3ad42198e030b3a047201bc4130072046c0818831006e1aec06b8ebe806f08c401b805307760f9401984a5106247ac020803f008a00ec7e8811f01ca055c1a58731158a092c5294045935a3f04836404180a60eec8f58041038e4bc47e891ec806f0f9401984a5006e3aa40218045084e014c02883bb04d21b9c7e0411b875240440ac8e070206046a0acc6bb16de48543998ae316760bec1268b05216e2afa06fc08d013704ec98d8039082635dc29982230136081475b944f1529026e98d80090c3e04a4418809b028214cc1d480df16d24f1475f409b828235dc510809b1d7d0506102820d1cbd037e22880df1cbe03546f440df8282037c07e8ec5278a1aec0f241419442381a09dd4610282330a094c6250016188a00dcb751b7a166c97f8d76802735dc6de8da702d236e2004c01b00121bec009812f0036464c00d80090252002c09d817902b2342468993d102f7023466a41798276006c094800b02b234246868cf5137e12da0acd4630252006c09d800b1b164e9c0a8c3db1b25053e0d98fc31a8d05260d88d8a828b45246a3413b825239a468583791ce104a600d81290012004c37d812f89da0414090937d02ae40d417b89928253006c0048013001604a402f812f1e6a518c6628ccd23be452465b412f8036464c094805f0036002ca3189bf022b045465d412980360024009800b025e3cd4a318dbd229200e411d83f5025104be00d8009002604bca319149198635dc6da8d4d040e38fa097d1930035032e02f8cc481171e8485f8f2b1e42457a023c12f10160ecc023404d87b2331a00dc08b1b22022c6c28009011601347f186fb00361b4c35b80cb006615349a586951f662f5a06ecfad1435032e00486b702ce012c0968b890752156c0eb8a61037a1df43b180628037006c004808b009a3f8c6b88d8b0052137c35a82ad03620eb48e9408b81163684045801b001201347f186fb01961b4c1ad8dc509ca101435c8ba317822e240a28b5f140e0e9c5eb86851ba1032e045801b001201347f18d7f1b8a00a420281b107120f5c1ed87b71b5e375c3a688371ba229e409d408b801201347f186fb01961b4c04589f5028a00cc2a6934b1b3e1a543428bd6811701347f180090df6032c369801b0d6e0514019854d26961a545eb808b0d0a370a045c0090df63f8c35b814509be2f0427981f700660f8c2528fe30d6e153437d934b0d2a2f5c5c49081252a2abc20286851746374c2098f371f8603741dd83bd011505165c483a903ae29841258255159e2d7c1a28f7e8197006c004804d028a032c7f18d9b09be1ad40198fe30df61b4c0a4835b16be0544633804300820e9c86e40cb828a032a0a4c6fb13ea1b4c5e040cb9fc6366c6cb84df0d6a0f5c06541459fc608340a2803302920e9c7fe841302f105269e2817b21121ad440393110f6604d46be4145828a0ebc1eb92ff1ae905160a28d75096e36a20a2c1451af213940a4414589be0fb43e584051581032e1f680a587061f2a026cb75028a36140658145197a006c004804d03ae080c27280232532361c1eb83ed0f961d543d8804f23ae44540758401208e351a026c00909ca008c37d8d8f0a1a1a148da80a50f6e1ecc01984bf0e9a1f349a5856b0aca4f0c34a81b30a7601345df8041029a18ba065c1451b0a051465e801b001205140a7855b1ae2085427293090292032c03b414fa78a49f43db87b3097e1f346b891d51f3905261eb930c828b05145ba40a5875202945c34145a8c6006c0a2820d0012017c27293b306b61adc9888ccd197620dc0eb83d519823e743e587d10f923eb43d887e70f7616f488a87150a1232dc341859303d23f0a0a2c01b0012083402f8cc909ca1434342835b0d6e056438a401b80363622064c7b7097e148200dc0c91fc6006c75b8e8f028a381c20580090df61b4c1ad80fd0d72104c26d89f11736053c5a441459e6e0eec0638fe300123adc37d86d306b61ae40a2401b81923f8c004801b1d1205f4209814902fd05f60648fe300363a2400486b51e6e031c1dd817c803700240648fe30036104c01c817f8df61b4c35b8ba280370324086805103de00247f186b72622023435b86fb0da6006c9558bc082fb1bec369835b028b2d7c99e869d21f903265ba80c91986083c0048d990d6e353407c82e68193330c1078009018e330c0a280c882b3512c42041458df6452487f933d1ec642fc0c5869d17b503268a48db71b324de46da400982b23f8c0648009028a36546d28dc9080a13648a48d5921621edc3da84bf1e26464c1988dd882f7370c5ee8d7882f30dec5b5414582b2)) (q (ReplayFast.packedGroup 6 0x946c9401b8036002400980190076344468680370d7633d4037817a807700ec10b8b728077362c156883a806f084c98893090d6e344c012c60d09f5006e0048013003208c46428d0b1cee080c0128e71006e365435b93111c924e2400d40378046004c73b8c85001208c43068e790b3640fc18c8e4903ae4e240388df2804b008c07f86bb009e3ba43ac83b31e26101423f4019802636140048129006e044401b9193004a004c00c8037001626fc686803b002600640128d0d006e002c4df84b7022500ee9aa8cd4806f002400c8013006e3f8c5f78d0f1a2200ec03b8cd50113009c2ce8201208101de118817280773f8c6888d0f0a3e33d201bc0131b2200dc0098d8f007616741009041004e02346fa403b802600dc6c7850d00ae02346a3403780263644009803b006e147c7254073851a0ea41248ae4806f004c039803b0a1a4d6c02b80371bc901ce00980191a1e3444686850d00ae33549ad8112807735f4742935b1cf5009600c80131a16464c00980191a1639d47f18e711cee143402b80371be5006602594630032012c00481290026363c0128b750016364c01d81111b1500ee0ff802306fa463471f81451b1900960258089001208c42868203024e4ad407c83f71b15006e0b98df28033004c00c804b001204a411880891b1e35c4288815f0c8609140d980711a8d006600980190066363c6b88d8b03f6190c71f814e80330064009804b00ee4ea46c54019801204a40098e75003239240af8511048a00946f94019802639240d68e708027026c00d8013003201cc01d854d1fc60024118809117ca33340528ccf27a205cc65b40a59fc6075c5f2823100e232dc972813f198d02467f18009001618341ea8ccb199e1adc0528f9c80770064004812909e2006c0098091007603c430f403b80663f8c00583e5094a00ec6658cc90b3a41040138197196d0246039801b00323f8c04889bf00ee33240dd8ccc8123006c00c8fe300160f545ba8077199214348828a2f223a200c403800104961eec3d987d9072615ac21a838680e7006c065403d806647cc1d189f320a1006e02f80130032002411881f5186e10c2009c09b002600647f1801b197600247f18cc3007a01cc1d389bf199a167c11792bb240a0a9c66587830a76184c40791f3199e413c1f18cc680e732ec5ee8cc8807b002c41b80b48037017c00c8009007a006c03986131b7e35dc6de83f50b3e48143c1880f209e0302039c1f51aee057c6de92051e0636e201ec00b1aee02445b9401380323f8ca30803d002600647f18009019a035c00586131fc632ec66780731999035e5ba80d3a72e32ea066c03d019700647f18cc28123008c961851504961dca01ec05f002600647f18009012236f46bb813d0036184c6df803d0db603060978db68123008c005860d1b7e2dd46bb92c30d6e14541258b2e802700647f1946100323f8c0098091001602d66648ccb0a3e32ea009c05f0046004c0058dbb1aee4f140608db8813700647f19460812301dc65d8cc902d23332020c04928864a5a00dcfe30035009627880c71e960db416a40198082464c04880190012026c6d08d9b004a153409480d70c3d00960048091006600941d380b4804b026c6b980411b42367c0db931b1a92009489d409b812200cc004809b074e153405ad299240e07342bc80c523e60e8c1f189b11f8218fc0b2409b803201040488033001208c4094861f07ca129404d80b51b8637142ce81f701c604746e08d4f09de031c086943b1f8502d604d8019016a136408083ad08a24d546e691491aa902d60ce83ad075e101426c86bb144a4b5204dc041263602d4106809b019502d66e88bdd1afd026e53c859d25fe41e46a2409380524bfc1d781b0812301048c98091003236846cb81a11b3502460209193003201040488dc51b520f5c0498d4f222a4b943d98dc10f9a0fb426180e881274b5c0468d788123006404883d5011a06749aa8d54812302d40208019001202440498d7525ae36ba049c3d726aa026a048c0c7021a481c0088093012203341d783d71aea4bfc6d740cd821a031c20090c905ba056c26183ed0f961f747d687b1071200a41988d7e816b02d46cd80b500820064066800b1e6a365c6cf8d731b460f5c06940cd816a002409480191b42187c06680d781c20ce2066c0b5008201146a48da11b3e29e46b98025018102d602091930082011405a80cb9a9e009c6e28a2f1b8502d60209193001204a402080190c3e01141ea9355106235449908d54813735549ae8d44808b0ea40674041a8c2006406580410032002402f8cb7004e011404d88370c1a330427d83d723b90116013805f008a002c04dc9bf03610116664816316e9010600c80cb008a002c00c805f137e06c40148040808b0064065801916ea017c1068a210083023465d403b83ee07fc4cd4039a1ae4a4404940198276464c00c8d98806f3cdc06780b50751006601b80190072002437d8621106e3adc09d86b7041a4c4472d81d7007e380c9939114807300dc00480190df6188441b813b0da60d6c35c803b03ae00fc01c84131692294c633824b0a362b1201fc00904623cdc063810d1f86411c0088031005e18dc7cf905d20be055419f84f28077006435c835b0df61b4c01b80090c4220dc09d8141007600e42098b49007e397c703828d05d2) (q (ReplayFast.packedGroup 6 0x14e26c8d5f0d7603dc0298d7280db090c234807d00660f8c25280b31a9213640368d7280fb0ea406784d90232104c1d4853307da1f2c7d6807d080e29e45b4407d9bfe01f46f3411987ae365a080c01d1b3502ce063810d233611b2045c01d0116331435d8101197203dc051c201008d022e65f801d01660f9c0518033106e1294094811f03a2046493a823506c61bbc997841320d61b4c35d808b16922ea45d38705199d047e00e8cbf0166028c0198837025208a408f897d0a661b4c35d8201155104a6695859d0402147c8208cfd004e49d466e40a3814602cc65f801d048611a4094860f00e61b4c35d801d22924cbc2098ba2825332fc05180b3003a0f4c1d486bb0252074402480c7265e104c5b782850da504a61d48cbf01660074114811f025207e44be9458816726fc0ce80a3998a007680d813b203600740518cbf016620dc0cc859d04023c648208803000a009c78e81eb27062692059c0a3197e00740a0860f02722f942ce84e705da0f9c610846b093e04dc9db89a50f963eb410085b90d621adc4cb83f10f5a13ac37186a301660cb49c241418272167427382ed03321434100806e803b406c00e413d80c235b200ec0a3003a06a209dc0a3035104ce20e8564825f139c65d939507d9007680d80a3003a04bc09980a3197e166c2a681990a1a04ec10092e726fe00144018f1d270607aa09dd399134904be051812e826704cc0428133014600740518139197e04ec176855b03a2059c12184e717c62f7c9db87cb0f9a3eb43eb820121d64ecc99185130a16265c359861909d629540de89b90eea1d44201841f088d04ee09c8cbf03320bb410092ec826f139c96f93b68267028c80d812f997e32ec10993090039048e8db8d72823300cc121846903a24d2c832939e81470e041f184ed02422ef405140db82c248ec6ea91e680d7183c03581d1048611a41b48fd904b207249cf406b83a2090c2348ff903b601aa064c36f09da4502039c1dd20960dbc9ea84ef275e036c119868b273d01169cb8d7c806304e40048469023201cc02280c9198a00c40048e9503fa4c4435b86b108ee3b3a064c0730a3e143c743837f07ae084c184815f1006201c78e91270ede45fc227813705e63d146fd40458272002467e8045006235f2022ce530ab608040648027008a37aa064d38d1ca501ce0048fe309da01cc09780c90c1e048c004860f08b20f9c2768fdd078a3f8c09d8213026504ee66b8d21051a1adc2728af3268a2f02064ca330192346a039c55b0a6604bc28f80090ab63f8c097850f08b20f9c2768fdd078a01cc66b412f9fc632ea08cc139023204bc6bc82131b364c24197412f80121164276812f018e0f1408786351fba4b4c7f6412f825e04ec09e800903ba510c848413d9fc6346c69d8b25261104ee09783a903fa04ec2768133a6221ac4099413b801207747f18d1f276641dc690412f9fc634146698cf727a204fc68341198272156c0978119008a331208cc0c7001213b41e2810f163a0ea434092d3023104be2ad8533025e35e42878d4f251e09241468ae4825f156c29981391fc632ec8dc928f16fe04fc30d411f8452047a095c0ff002504a61eb812702520674695412987ae47641eb819d19f9049e26c8414823f18441b786e309de0f2a089c0c705a903e622a811280df01bc2db409996421d5c3b287530f761d6c3b880f9051a08440108099088a02042af936e82371b24278849280eb002403a411388a61e9a074c021042a03a4027410189b2139c67740f189ce13646b240e988de4c8a072c22f007d038e22f810900d2443c836940113064b3416440e188be042417140df83fe13f2041c107224601441dd808281af05440d840cd87b23632065d3c50b79026e0058cc70c2a00d466786c904ee133404d40c981923c42060cd4f27a2372205ac10509da04848b98fb918a2055a052c05d007d028e090937c81370dbc27887430e8e42bc9108440812313347e4408d880e113203ec6bb042628e203bc465053101be40293b680db1aec07e80538426011a021cdb1001636ba01fcd6b001635b201dc6bb01fa05ac0d387e2806f0eec87e40318206183c1f3812108ca3f948b990f500a613041de85fb0a8e02ba017c413020e5122012c6bb0a2a44a401287b707664b02012c7e52251006e1a183471ff5004e35d84d9008d002600480131b09002600d9193001100661eb8d868013009400d8fe30032004c0048231005e00cc2a68837074e4a640218ffd0062188412481cd0af2160c062807d08260e8c34089b11fa218c431d8d910daa14545768b9f06262d0a017c01300363f8c6c580190036009401b802f002600ec75893551bed00ee00c801b004a00dc01780130d7601bc6a340319bca393c72586bb00dd00be004862100263f8c11880c7021a033c903858f006200bc82384010c6e3f440ad84c309de39bc1f687cb0fba1ec41c48029011a393c72580a31c9900de009801b1fc600642ad80090bca18346ca86d3006e00ec03e841316de29d42bb858b0b1e2e7c5d08ba714a60b640d2403b80363f8c00480190c1a043406780510b1e00fc11140378d6e1ae473e401b802632f401280130012006400d86131b2a002c0368d92804b004c6c4401b8026006400d8cbd00122dcc1018c232712351c01280771ae1009698893090d6e) (ReplayFast.packedGroup 6 0x3246ce400d800e35cc10a81390012365c00e8da3006200346ce84cd02be167410a8021276e1f2c3aa8fad0f06013ca0585b8801b167410a80131b2e0dfc08c821500424edc89e87cb0eaa3eb402785b908de0032018c007009614142998a7907522a3c5bf82650c2201246d287a1170100766cb8d73042a0084043839d003a36748d387cb0eaa3eb43c1804f26460c3494f401d8b36365c1bf821500264edc54b87cb0eaa3eb4074800d801a366a009c009185613642728d9b1b4a0f149ea8d49045a1efc00f400d801230ac1e2801f1a91001e00980310a9a007400680071b1a014c2ce8d851b160df424e4031801a001c0048031008201846af8d652642359a020c031001a001c0668d711b0a00a40a4403180624bdc003c031002600340208057008a195c02a80070cae04e4026845106fa3bea003c2190cae04e402a8045009a3c9c1e7909501d6020c003405780620dd4020404d8cae0dd409c8f27079e366c2288d9706fe3bea022cf27079e01f46e04041801a004c01880410cae0154022804d02720df40299397232235e2029d01b006101367f19189066d011632b8d971ae601142ce813920364b2c6cd40458cae365c1bf8243025a3f8c0318d9b0ebe114426382130ed616740af911f011e1f1c3f480a12755010619e8d9c807b00ac778403ba24a039a018c047197e004c0068031007600f45f2812d048611a40ee804d0082333441b8cc109a226948c48069198a042422f8fe9221e417405f40418b364b9499091a7196e33143e58783013e43fc0ae82f3040207aa01ec0d3197d00ee0068cc6806300340098cbf198e090c026803100c61d842a68cc117be2f8c100859d099a0df4037913d0a26142c07c4031801a32fc02680d9197500b61d3903d018a07740828041007a4a042a584a28027003400980530062002401d802d01da011403081011b15011696d87cb0f6246d401380611e5e351a016c00d0026014c018901b005900ee018803b00c2363201dc0091acd00c6018803b008a372c79383cf00ae020c6a9405781aa370a022c045007700c401d80571e4e0f3c1ec8a5f00e1015e79383cf00ae020c6a840578a1a015c6e0403b812200c4044901b01060f6404984c700764c34067409387b237ac6f084d52619024628f8d7a80db084c20580fd004900c61ba807b00623f8c972932107b203646f5403180620dd4022403180da425410c8031075207440198ff10296167496e820104d64104401822d260d01b62868fe300da01ee063817125d501b60368ded26b63832036c057272e398a029c06d08d2011c029800d009a331c26683ed0f963eb403d819880a733240298013001a0134266807187da1f2c7d692dc80a7003402680710f960fb4029809080e33eb40494053801a2ffc02981d10026139469b807119be44543db84bf01270034699807ba5ba004a036c243008d014e009897d001a0134029809124f23c441c3840519f9014e0298047002625f4006804d00da01ec097819880f713349868ce880db13341f687cb0fa21ec43a68f1107160e1c6be80270802334c9dc80c7021e06cc969856b0d0a341a029c013001a34cc28f8cfe803b090c00484b88027004c00cc2430145004e0068013197e361480d801d0032297c1f687cb0fba366c029909501d6367435d816a8033406c019905506ea006201dc6bb0155006600c8e9b1d2a00ec0898dfe8033006400ec3d91b39006600c83ed0f9603748ec8e52803313642668e928027003465f8d85002601546cd8d9d1b2e11441bf9187234d004e7f18139075200c402a8d9f09ce004a006c06d00c201b4006801d00f602bc6c584e7001206a41568019106e153406b80291ae100660048c21003212bc6b8859d18460df435d90a704024cb41da87e31a8e113c3c4830a80db003400e807b015e0024045806d02721534049407b801a032c00e802d00f6018400480ed0203143427082ad070e1edc3da84bf1e260b9203dc01d001a032c03d802d80da022c004802d01d9032e00680af9b0a028e03080091abd024e0498d5a811700246ae407b80c2362a036c0091ac9011e00482a4802747646b9400d803a022c036801300fa42540758219008e15341ba81390f86001e2a684e7082636a46a7837b07ae4454224807b017a09e43db87af0846003400384bf0f121eec1ca81d1051206542848d4f187230f4121859d040228a4145819b22fe079c17a90eb0f1d011e84a81071b8602246a740318432154c84a40138116004c32b806d003a00c409c8337069e12bc35d80f7265a35143e181ef008d00c604580130cae04849fb80af1ffd004e036808b003a00c400980a280a306c41d681468027004c3e186bb03de4e5c6be80cb100e1ecc09a40138026014407581010426101401241018d764f1402b8ddd09c2473a009c6bb03de004c08084e101ee3fd2080d219225200943db80fd097e0c246f14013a78a015c00980cf81ee3772051d3971af100c6036808b003a00c405180cf01660ea2051c6bb0a664f14209918f0242040c58d90f5147613bc3698405173d00c6045812d00da007401880b323de07bc05140b387c600cc252824308d202ca051d3c50b3a4e5c16b903e8063090c018406d811600740368d9b00fb136484a80eb0d76028a036c06d0202195c08c819c80db022c00e810100da)))) (q (q (ReplayFast.packedGroup 6 0x10c1eb800b0022371c6d180410046360485987b30f9a455c6ed8017000e00240058dc7189e368c1d484d9080a050c6ab841301f6045c5b384ef1b9d004600b8007008216bc0528017000e002c6d18041001200440198013007249d46e792e51aad004e00480070016368c0118c4f1b02004c6ed81cb1b9e0f141288d568023002400383cd002e002c62785af17f2010c02281d104360c8c4c6801120623f64056852d1ff23b042df827b21220fa2022c017000e002c6d180410046360485987b30f9a004c00b80070016376c27293b68083005c01ec007001633348868009027a364a015cf2f1a85006600c80071b0a443465f4017802e017c00b8061005500d60048d5b096e3592015c01704860024015802d800e3cd465c402b8056005c12180091ad22f746ad402b8032005e00b805d000e00b479a802b197900b6016802b002e363c9c78d70805b3614015c017006a139c015827f0f961f743d8805d000e443428280b7005a086c0e8800b198a10141c385092476065429c92230d5a0b6c30b8cce806b005c015805d000e4434273827f0f961ec488a803506fa32dc1ed8007221a1414273812d0b3e44f4227827f0f921eec01e80331fe2030c02081090a9d01060208006807b001c8868cc1075200f48064035800e443428284e704fe1f2c3d880b7005b017465d402b800e443400b805d197d005e04583db000e44340158017005a32e49d38d64805b001c88683db006a074410d92eb006200b41ed93a7018100d603d8007221a0f6c01693a7051d00b665b8cc51fae4d4a00bc017005a00d46a18007221a32e409c8c190b5e2fe40228d67234e1f2c3d891d70802038a022c007027201061e683e301c100d6003910d19724f44972899702ea359a016c007221a32e42828d5b016e1ecc3e690c1234e265c12f8d66802f001c01a81d125d6086c01683a9006641548638017056100b60168006807f121c7a5403580f600d4003910d0a0a4c946a280b70f661f3486091a71ab205d46a84035800e44342828cbb016e1ecc3e690c1234e333c0648cc680570f6c0038d9f1abe00ac01980351b361e143e687d7007e074410d8ff124ea00c405c8d49011a369201fcd9b000e443465f8d73008211cc6a44035805600cc6cf800707b6002c01a8d7303a2086c01c8ff10062367405c87a11b4a13348d386850db61f443e688150fce1f5c3888713089a1ac41ab840104d608b491b85ed097a29940a68a7f083900d601580331b3e30ac003910d001601146a480c71f860f14087848725a6054c7958d9d02b636947f78685006a1b6c132803f15690116003910d197e00346ce91a70f961d54590403f800e44340fd8cbe8057367c003910d197e0f6c1d48d970bd2367401f8d9b0f0a1f243dd900d00563bc47fe8d731a9201060fd87d2807f001c8868cbf18560f142768459007e074410d802c807f352400383cd1ae609240918099042229c457384010b9a124a01cc00900660f8c7f884a5018a00e201dc0071e6a002c0d7821b03a211ac01892eb024e4cbc13f87cb0f9a1ec43eb90b1070e33846738509089a40c405c8ff080733fc4003821b03a216bc5fc92752696431c06d8017084e0d8c092826b012a4e02018c617227d00b680890da803b001c1e6800900160dbc9ea84f10d923d2c540874306a61be431d86a9082e046a009c111000d003600383cd0169001e003800d04860024085400d800e3644009805d003a001c0068ccb27963552006c01d002600340038ccb1e4e139c1e78dc502de0eb49aa401d80260174009801d001a001c01680f7080a35fc6658d5500520e240a387b70766113c3c490fd0f860bcc0f79202805b001c6658dc51e5e355200ec01301de00340038409017a09e41468d7e8027007400687c5003a004c003802d06ea35aa016c0071995004e009801d800e002471340138026001c00684d9003a0eb41ed83d707b205bc021803f1b9a332c0598d54803b003423580070362009c0148e1d1a0637bc063810d250601a401c910f0075004e0038ccb1b8a3f8c6b5400d9b42001e003800d0026016c00387c50019004e1788008801b003402f8006801b001c3ff800d1b0a0744615801d006611a4003927526963fc46a480c50b3a004c6d193e920d608f46d24013800e00740068d85006649d46a4802d1b3a469c00987ca805b001c00e800d1b0a080c01992751a920f6c3e98d9b02ee03246d2401d801a11a40038d9700ba357c0048c2b03a20074101802d1b46183c825806b20e208cc9cf82b3001230ac213860f07ae0b3c0958da51b3601cc27892d30d163674217809d0922029a016c55b184a30a41eb837f02ce166c0168d9d099a10848d3806f152e1f2c3e4845508a63eb43dd8f4d0722194429f93f2805b00b43aa87cb23fa3e746cd813f1b4900b60048c2b025605b46cd83c51a9100760048c2b03a20f5c025850507524bac19190130092352401580b9003a368c10182d10fa636741fd8d9a803b40343de80138eaa05b2006c00700ba001c6b9802108d200346af8013001220dc6d18c2b14de00b46cd4013800e35cc0108a79002600246d183e51b3e30946148033016244ec184822d036606e40da8803100e41ac9758f1d0fae1f646d28d4902621a1427280bb0265004e004821507b643ac25f87d11f3a1e148d38da51b36) (ReplayFast.packedGroup 5 0x4f2c0154007800e0064011803b04b600e2003c0190076000c3e2803b0032001c0118019006603d420280de800f008c01d840500064524018804900f200aa001c0470022008c01a803b080a013c20980090066137402a8039002200d4001802b043e00fc11d800714cd013e011803b080a011c0088035001200cc26e804f00ab005c8538fd32331013e01f823b009d000e00187690f124812028c59d00a900961bd8024805f041c232802f221e019c028405788be09ec20780a8803701a400d810720710156100928880a71194185404f89ba041c79783d101ee26ec27a914d0962013a028c069020e00bc82e8295257e0b2482481610555013e083806900ed0136853820127ea1f8a025c4dd0d764cb2024c1af0081011628a912904264d02001c0fd00050096109802480870f740474041a8a60022003c007085900fe00383f4807b001c61b403b800e366201cc0071a9900d60038dbc8067001c6b14031800e36da016c0071b7100ae0038d768047001c6da4021800e30ca00ec0071b4d00660038cc2802f001c6dd4013800e36fa008c0071b110036087803e800f004400680070016368c0258019008d004601e800d8026012c0238023002e003424f80070022185400a80131b4a366c2cf87ff0022001c00593d5035e07fc1168d7301fe421401091a8802f004c00c8011000e003424f8615002a004c6d287ff0022001c30a801c801b004c02e800d0026006400b80128047004c00cc6410021003600987ff1b3a004c0088007001600240d781ff1ae600840068d9b01fe45240908465009e3524091875b0eae101c3c48765010201944f5401780be022a009c013002e0064011802b000e0f440308f351b160ab407b8d712246351c0ec84aa8057005c09681a88047004c00c8007221a00441ed800b035e045200bc01300320f6c0038017001232e40788d65006a4d4c10f80591a85005e009801907b6001c8868cb9198a00ec08a401380ea001c88680130022005c32b82ec802f0064003910d002248d465d80290026139c30a8137276e32dc1c687ca802700640098009011632e40168d5b040a005c6b392e50055005e0088139074e00cc1ed80070b5e0f8c1d080e51309004e0088007221a32e404d8007079a443405a8cb88023001c00580171ba6010400b80070b5e029400b8007001600446e380411b46008c0048013006600c46c092751aae03ec0284031800e002c6d1802321661ee43ae87b51e2610140188a191b9d00c6003800b229210446ab40138012005c003800b0022371c6d180410b5e010c1eb801303a2086c19180312062376c284821d22ad004e00b80070b5e)) (q (ReplayFast.packedGroup 4 0x20dc00e804b007200440fb859d007a00843db87af0f12498c0298030801b11ac001800b002e001c008802b26ba00ea003c03b001a00640ff80130072003400c80071c85004e0068019000e004c00b800b09fa10040548002800f003400c80f3000d004e006801900fe00ea006c00d0056443400b80130072005479780230d76025c17980372245005628a803a80270034015910d002e0114007d01b0045003684a800d020e00e2006c0850046443400b86bb212a03ac01d82192162009c20587b70f6a12fc3b3859d0402120c2dd40078066001c015800d06ea0062006c00d000e00ac019803b00824c9401c400d8ab6003c01d4007806600340098029002e443400c8211004a0f34005803d004200ec01a80150c2a00b405b87b90eba007c01c80570286001c1cc83e8806b00f41e28bfd007100a6009803b00521454028400d806600347f18019006a00fa006c00d0072008c0128017008b01b401d400d807a0034011804509de000c018800b002e034401d4045807a0034063836f02b6043400c8025007f005c178803a801b13c4006403580660444012c00b0005001e121846928ae41647e14003800e000c01a80230076101401f803901fa443400b86bb004a00ac85887b51e260dd424084dd006500fe01d8405221a005c2cd86bb008a) (q (ReplayFast.packedGroup 2 0x16740028039023a00ea002c46b0006002c00b8007002200340fb859d001200cc01e8021005e3f540184001801a001c008846b0006002c00b859d001200cc26e883703ae007401d804b080a00e4009906f000a0004021803106b203dc02681070036092c4ce4013800e0024019800d08d6000c00580170076) (ReplayFast.packedGroup 0 0xe0024152800f08d6000c0058017000e0044000802d03ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32885 : (runProg 6 (evenMask 217) (s32885,get4 s32885 0) p32885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h66 h68 h71 h77 h85 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s32885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5176,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2117,Z6086,Z2117,Z2117⟩,⟨Z2856,(R Z7255 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z484,Z4204,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z6458,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7678,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4492,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u30 Z1504 30),(R Z5659 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u121 Z2523 121),Z6955,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3268⟩,⟨⟨Z916,(R Z5020 u36 36),Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5776 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2685,(R (R Z7093 u7 7) u71 71),Z2685,Z2685⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5283,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 Z2175 44),(R (R Z6122 u7 7) u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2909 u104 104),(R Z7426 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z529 27),Z4288,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u27 Z1362 27),Z5492,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2385,Z6578,Z2385,Z2385⟩,⟨(R u121 Z3132 121),(R Z7763 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u77 Z754 77),(R Z4556 u36 36),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1520 30),Z5688,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2568,(R Z7000 u98 98),Z2568,Z2568⟩,Z3296⟩,⟨⟨(R u91 Z967 91),Z5081,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5809,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z7134 u7 7) u71 71) u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3602⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3888,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5361,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2236 44),(R (R Z6153 u7 7) u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2943 121),Z7482,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z592,Z4352,Z592,Z592⟩,⟨(R u91 Z1389 91),(R Z5550 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2434,(R (R Z6892 u7 7) u71 71),Z2434,Z2434⟩,⟨Z3187,(R Z7810 u104 104),Z3187,Z3187⟩⟩,⟨⟨Z806,Z4624,Z806,Z806⟩,⟨(R u27 Z1572 27),(R Z5716 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,Z7035,Z2616,Z2616⟩,Z3312⟩,⟨⟨(R Z1014 u4 4),Z5115,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1895 101),(R Z5848 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2786,(R (R Z7158 u7 7) u71 71),Z2786,Z2786⟩,Z3661⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4132,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1236,(R Z5413 u56 56),Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z6218,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R Z7544 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4428,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1423 91),Z5606,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z6913,Z2450,Z2450⟩,Z3239⟩,⟨⟨(R u65 Z859 65),Z4692,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1631,(R Z5749 u56 56),Z1631,Z1631⟩,⟨Z2656,(R (R Z7073 u7 7) u71 71),Z2656,Z2656⟩,Z3394⟩,⟨⟨Z1037,(R (R Z5153 u36 36) u56 56),Z1037,Z1037⟩,⟨(R u37 Z1972 37),(R (R Z6030 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,Z7196,Z2804,Z2804⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3814,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,Z5181,Z1108,Z1108⟩,⟨(R u44 Z2132 44),Z6098,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2887,(R Z7270 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z497,Z4236,Z497,Z497⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨Z2367,Z6474,Z2367,Z2367⟩,⟨Z3089,(R (R Z7742 u98 98) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u77 Z704 77),Z4508,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u30 Z1508 30),(R Z5670 u36 36),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2541,(R Z6972 u98 98),Z2541,Z2541⟩,Z3276⟩,⟨⟨Z924,Z5029,Z924,Z924⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5784 u36 36) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2689,(R (R (R Z7110 u7 7) u71 71) u104 104),Z2689,Z2689⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5318,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2217 u108 108),(R (R (R Z6131 u7 7) u71 71) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7445 u98 98) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4304,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1371 27),Z5497,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,(R Z6622 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3143 121),(R Z7771 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u77 Z766 77),(R Z4572 u36 36),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1525 30),Z5692,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2580,Z7022,Z2580,Z2580⟩,Z3300⟩,⟨⟨(R u91 Z977 91),Z5085,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5816,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z7139 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3616⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4064,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1206,Z5370,Z1206,Z1206⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6160 u7 7) u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2947 57),(R Z7504 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z603,Z4368,Z603,Z603⟩,⟨(R u91 Z1393 91),(R Z5568 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R (R Z6897 u7 7) u71 71),Z2438,Z2438⟩,⟨Z3198,(R Z7814 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z813,Z4644,Z813,Z813⟩,⟨(R u91 Z1586 91),Z5723,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,(R (R (R Z7043 u7 7) u71 71) u98 98),Z2627,Z2627⟩,Z3317⟩,⟨⟨Z1019,Z5127,Z1019,Z1019⟩,⟨(R u101 Z1901 101),Z5852,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,(R (R Z7162 u7 7) u71 71),Z2792,Z2792⟩,Z3689⟩⟩,⟨⟨⟨(R u77 (R u65 Z437 65) 77),(R Z4152 u36 36),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1245,(R Z5427 u56 56),Z1245,Z1245⟩,⟨(R u101 (R u77 Z2322 77) 101),Z6328,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2979 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4444,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1427 91),(R Z5615 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z6932,Z2455,Z2455⟩,Z3251⟩,⟨⟨Z894,Z4708,Z894,Z894⟩,⟨Z1649,(R Z5755 u36 36),Z1649,Z1649⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7078 u7 7) u71 71),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3418⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5158,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6044,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R Z2829 u56 56),(R Z7207 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1112 30),(R Z5189 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6104 u7 7) u71 71),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2894,Z7282,Z2894,Z2894⟩⟩,⟨⟨(R Z506 u66 66),Z4256,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1331,(R (R Z5469 u36 36) u56 56),Z1331,Z1331⟩,⟨Z2374,(R Z6534 u98 98),Z2374,Z2374⟩,⟨(R Z3101 u108 108),(R (R Z7747 u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨(R u30 Z1512 30),Z5675,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2557,Z6979,Z2557,Z2557⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z933 u66 66),Z5064,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1786 u36 36),Z5789,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2693,(R (R Z7115 u7 7) u71 71),Z2693,Z2693⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1173 u7 7),(R Z5323 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2222,(R (R (R Z6137 u7 7) u71 71) u104 104),Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7462 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4320,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1380 91),(R Z5505 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2417,Z6658,Z2417,Z2417⟩,⟨Z3158,Z7794,Z3158,Z3158⟩⟩,⟨⟨Z783,(R Z4588 u36 36),Z783,Z783⟩,⟨(R u27 Z1558 27),(R Z5698 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2589,Z7026,Z2589,Z2589⟩,Z3304⟩,⟨⟨Z985,Z5091,Z985,Z985⟩,⟨(R u37 Z1883 37),(R Z5824 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2758,(R (R Z7143 u7 7) u71 71),Z2758,Z2758⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4092,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u8 Z1213 8),Z5384,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u37 Z2278 37),(R (R Z6165 u7 7) u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4396,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u27 Z1398 27),(R Z5583 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2442 44),Z6902,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R Z3207 u94 94),Z7847,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z822,(R Z4660 u56 56),Z822,Z822⟩,⟨(R u91 Z1596 91),(R Z5734 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2641,(R (R Z7048 u7 7) u71 71),Z2641,Z2641⟩,Z3341⟩,⟨⟨(R u68 Z1027 68),Z5132,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1941 101),(R Z5859 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,(R (R Z7167 u7 7) u71 71),Z2796,Z2796⟩,Z3694⟩⟩,⟨⟨⟨Z459,Z4168,Z459,Z459⟩,⟨(R Z1251 u72 72),(R Z5433 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2341,(R Z6370 u104 104),Z2341,Z2341⟩,⟨Z2998,(R Z7661 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z684,Z4460,Z684,Z684⟩,⟨Z1446,Z5623,Z1446,Z1446⟩,⟨Z2477,Z6942,Z2477,Z2477⟩,Z3258⟩,⟨⟨Z904,(R Z4720 u56 56),Z904,Z904⟩,⟨(R Z1653 u94 94),(R Z5760 u36 36),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2676,(R (R Z7083 u7 7) u71 71),Z2676,Z2676⟩,Z3495⟩,⟨⟨(R u21 Z1096 21),Z5163,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u57 Z2067 57),(R Z6062 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2839,(R Z7228 u98 98),Z2839,Z2839⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5249,Z1133,Z1133⟩,⟨(R Z2168 u98 98),(R (R Z6112 u7 7) u71 71),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2903,(R Z7401 u98 98),Z2903,Z2903⟩⟩,⟨⟨(R Z511 u66 66),Z4272,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1355 u94 94),Z5481,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2379,(R Z6562 u98 98),Z2379,Z2379⟩,⟨(R u57 Z3106 57),(R Z7757 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z745 u7 7) u13 13),(R Z4540 u56 56),(R (R Z745 u7 7) u13 13),(R (R Z745 u7 7) u13 13)⟩,⟨(R u30 Z1516 30),Z5679,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2563,(R Z6996 u98 98),Z2563,Z2563⟩,Z3292⟩,⟨⟨(R u27 Z941 27),Z5072,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1798,Z5799,Z1798,Z1798⟩,⟨Z2700,(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),Z2700,Z2700⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3880,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R Z1196 u85 85),Z5356,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2229 44),(R (R Z6145 u7 7) u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2939 121),Z7474,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4336,Z565,Z565⟩,⟨(R u91 Z1384 91),Z5525,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,(R (R Z6886 u7 7) u71 71),Z2430,Z2430⟩,⟨(R u30 Z3174 30),(R Z7806 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4608 u56 56),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1565 27),Z5705,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2593 u98 98),Z7031,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3308⟩,⟨⟨Z1004,Z5099,Z1004,Z1004⟩,⟨(R u101 Z1890 101),Z5841,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7148 u7 7) u71 71) u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4116,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1229,(R Z5404 u56 56),Z1229,Z1229⟩,⟨(R u101 Z2304 101),Z6198,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),Z7536,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u77 Z651 77),Z4412,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u27 Z1403 27),(R Z5594 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),Z6908,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3211⟩,⟨⟨(R Z828 u72 72),Z4676,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1620 30),(R Z5739 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2646,(R (R Z7052 u7 7) u71 71),Z2646,Z2646⟩,Z3376⟩,⟨⟨(R u68 Z1032 68),Z5145,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1960 37),(R Z5870 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2800,(R (R Z7171 u7 7) u71 71),Z2800,Z2800⟩,Z3739⟩⟩,⟨⟨⟨Z480,Z4184,Z480,Z480⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5443,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6394,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7665 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4476 u36 36),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5647 u56 56),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6950,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3263⟩,⟨⟨Z910,Z5010,Z910,Z910⟩,⟨Z1657,(R (R Z5770 u36 36) u56 56),Z1657,Z1657⟩,⟨Z2680,(R (R Z7089 u7 7) u71 71),Z2680,Z2680⟩,Z3510⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),Z5171,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u121 Z2102 121),Z6078,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2852,(R (R Z7249 u98 98) u104 104),Z2852,Z2852⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1105 21),Z5177,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2119 44),Z6090,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2857,(R Z7266 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z485,Z4212,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5457,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,(R Z6462 u104 104),Z2356,Z2356⟩,⟨Z3052,Z7680,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z699 77),Z4496,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u30 Z1505 30),Z5661,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 Z2525 121),Z6956,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩,⟨⟨Z918,Z5021,Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5778 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2686,(R (R Z7094 u7 7) u71 71),Z2686,Z2686⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3841,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5294 u56 56),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 Z2179 44),(R (R Z6124 u7 7) u71 71),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2910 u104 104),Z7428,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z531 27),Z4292,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),Z5494,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,(R Z6606 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R Z7764 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z757,(R Z4560 u36 36),Z757,Z757⟩,⟨(R u30 Z1521 30),(R Z5689 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2571,Z7005,Z2571,Z2571⟩,Z3297⟩,⟨⟨(R u91 Z970 91),Z5082,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,(R Z5812 u56 56),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7135 u7 7) u71 71) u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3603⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3891,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1201,Z5367,Z1201,Z1201⟩,⟨(R u44 Z2239 44),(R (R Z6154 u7 7) u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2944 121),Z7488,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4356 u56 56),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1390 91),(R Z5555 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2435,Z2435⟩,⟨Z3192,(R Z7811 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z807,Z4632,Z807,Z807⟩,⟨(R u91 Z1580 91),Z5719,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2618,(R (R Z7038 u7 7) u71 71),Z2618,Z2618⟩,Z3314⟩,⟨⟨(R Z1015 u4 4),Z5116,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1896 101),(R Z5849 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,(R (R Z7159 u7 7) u71 71),Z2788,Z2788⟩,Z3663⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u7 7) 8),Z4136,(R u8 (R (R Z374 u4 4) u7 7) 8),(R u8 (R (R Z374 u4 4) u7 7) 8)⟩,⟨Z1238,(R Z5414 u56 56),Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z6304,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),Z7552,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R Z4432 u36 36),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1424 91),(R Z5608 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z6914,Z2451,Z2451⟩,Z3245⟩,⟨⟨(R u65 Z866 65),(R Z4696 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,Z5750,Z1640,Z1640⟩,⟨Z2662,(R (R (R Z7074 u7 7) u71 71) u104 104),Z2662,Z2662⟩,Z3397⟩,⟨⟨(R u21 Z1044 21),(R Z5154 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1995 101),(R (R Z6031 u7 7) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2805,Z7198,Z2805,Z2805⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3816,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1109 30),(R Z5183 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2135,(R (R Z6101 u7 7) u71 71),Z2135,Z2135⟩,⟨Z2889,(R Z7271 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z498,(R Z4240 u56 56),Z498,Z498⟩,⟨(R u30 Z1319 30),Z5463,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2368,Z6478,Z2368,Z2368⟩,⟨Z3096,(R (R Z7743 u98 98) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u77 Z706 77),Z4512,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u30 Z1509 30),(R Z5671 u36 36),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2547,(R Z6974 u104 104),Z2547,Z2547⟩,Z3277⟩,⟨⟨Z927,(R Z5032 u56 56),Z927,Z927⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5785 u36 36) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2690,(R (R Z7112 u7 7) u71 71),Z2690,Z2690⟩,Z3525⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R Z1147 u94 94),Z5320,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2219 u108 108),(R (R (R Z6132 u7 7) u71 71) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7447 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4308,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z5499 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2404,(R Z6624 u104 104),Z2404,Z2404⟩,⟨(R u121 Z3144 121),(R Z7773 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z4576 u36 36) u56 56),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u30 Z1526 30),Z5693,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2582,Z7023,Z2582,Z2582⟩,Z3301⟩,⟨⟨(R u91 Z979 91),Z5086,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),(R Z5819 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2738 101),(R (R Z7140 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R u8 Z1207 8),(R (R Z5378 u36 36) u56 56),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6161 u7 7) u71 71),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2948 57),Z7506,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4372,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1394,Z5574,Z1394,Z1394⟩,⟨Z2439,(R (R Z6898 u7 7) u71 71),Z2439,Z2439⟩,⟨Z3201,(R Z7816 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z815,Z4648,Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5728 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2630,(R (R Z7044 u7 7) u71 71),Z2630,Z2630⟩,Z3321⟩,⟨⟨(R u68 Z1021 68),(R Z5128 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5853 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2793,(R (R Z7163 u7 7) u71 71),Z2793,Z2793⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4156,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u72 72),Z5430,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,Z6353,Z2329,Z2329⟩,⟨(R u121 Z2980 121),(R Z7646 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z5616 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,Z6934,Z2464,Z2464⟩,Z3252⟩,⟨⟨Z896,(R Z4712 u56 56),Z896,Z896⟩,⟨Z1650,(R (R Z5757 u36 36) u56 56),Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7079 u7 7) u71 71),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3460⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5159,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u8 Z2020 8),Z6046,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z2830 u56 56),Z7209,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1113 30),Z5190,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6109 u7 7) u71 71),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2896,Z7286,Z2896,Z2896⟩⟩,⟨⟨(R Z507 u66 66),Z4260,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1347,(R Z5470 u36 36),Z1347,Z1347⟩,⟨Z2376,(R (R Z6538 u98 98) u104 104),Z2376,Z2376⟩,⟨(R Z3102 u108 108),(R Z7754 u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z715,Z4528,Z715,Z715⟩,⟨(R u30 Z1513 30),(R Z5676 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2558,Z6980,Z2558,Z2558⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z934 u66 66),Z5065,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1787 u36 36),(R Z5792 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2695,(R (R Z7116 u7 7) u71 71),Z2695,Z2695⟩,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,Z5334,Z1181,Z1181⟩,⟨(R u44 Z2224 44),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),(R Z7463 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4324,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z5506,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z6666,Z2418,Z2418⟩,⟨(R u30 Z3167 30),(R Z7803 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u8 Z785 8),Z4592,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1559 27),Z5700,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2590 u98 98),Z7027,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3305⟩,⟨⟨Z989,(R Z5092 u36 36),Z989,Z989⟩,⟨(R u37 Z1885 37),(R Z5832 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R (R Z7144 u7 7) u71 71),Z2771,Z2771⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4096,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u8 Z1215 8),Z5388,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2287 37),(R (R Z6168 u7 7) u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2952 57),(R Z7525 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4400,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u27 Z1399 27),Z5587,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2443,Z6903,Z2443,Z2443⟩,⟨(R Z3208 u94 94),Z7849,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z824 u72 72),Z4664,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),Z5735,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2642,(R (R Z7049 u7 7) u71 71),Z2642,Z2642⟩,Z3372⟩,⟨⟨Z1028,Z5135,Z1028,Z1028⟩,⟨(R (R Z1957 u98 98) u104 104),Z5860,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2797,(R (R Z7168 u7 7) u71 71),Z2797,Z2797⟩,Z3696⟩⟩,⟨⟨⟨Z471,Z4172,Z471,Z471⟩,⟨(R Z1252 u72 72),Z5436,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2342,(R Z6372 u104 104),Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u30 Z685 30),Z4464,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1447,(R Z5634 u56 56),Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),Z6943,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3259⟩,⟨⟨Z906,Z4724,Z906,Z906⟩,⟨(R Z1654 u94 94),(R Z5761 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2677,(R (R (R Z7085 u7 7) u71 71) u98 98),Z2677,Z2677⟩,Z3496⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),Z5164,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u57 Z2070 57),(R Z6064 u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2841,(R Z7230 u104 104),Z2841,Z2841⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1134,Z5251,Z1134,Z1134⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6113 u7 7) u71 71),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z2906 u104 104),(R Z7403 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z512,(R Z4276 u36 36),Z512,Z512⟩,⟨(R Z1356 u94 94),Z5488,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2380,(R Z6564 u98 98),Z2380,Z2380⟩,⟨(R u57 Z3112 57),(R Z7759 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4544,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u30 Z1517 30),Z5680,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2564,(R Z6997 u98 98),Z2564,Z2564⟩,Z3293⟩,⟨⟨(R u27 Z945 27),Z5076,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R u37 Z2703 37),(R (R (R Z7131 u7 7) u71 71) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3881,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5357,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2230 44),(R (R Z6146 u7 7) u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2940 121),Z7475,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 Z569 44),Z4340,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u91 Z1385 91),Z5529,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2431,(R (R Z6887 u7 7) u71 71),Z2431,Z2431⟩,⟨(R u30 Z3178 30),(R Z7807 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u8 Z795 8),Z4612,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1566 27),(R Z5708 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7032,Z2594,Z2594⟩,Z3309⟩,⟨⟨Z1011,Z5108,Z1011,Z1011⟩,⟨(R u101 Z1891 101),(R Z5843 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2778 u38 38),(R (R (R Z7149 u7 7) u71 71) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4120,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1231,(R Z5408 u56 56),Z1231,Z1231⟩,⟨(R u101 Z2307 101),(R Z6202 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),(R Z7540 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z656 77),Z4416,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u27 Z1404 27),Z5596,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2447 44),(R Z6909 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3219⟩,⟨⟨(R Z829 u72 72),(R Z4680 u56 56),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u30 Z1621 30),(R Z5743 u56 56),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2647,(R (R Z7068 u7 7) u71 71),Z2647,Z2647⟩,Z3378⟩,⟨⟨Z1033,Z5146,Z1033,Z1033⟩,⟨(R u37 Z1961 37),(R Z5871 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2801,(R (R Z7172 u7 7) u71 71),Z2801,Z2801⟩,Z3742⟩⟩,⟨⟨⟨Z481,Z4188,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5447,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6398,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7674,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z689,Z4480,Z689,Z689⟩,⟨(R u30 Z1501 30),(R Z5648 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6951 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3264⟩,⟨⟨Z911,(R Z5013 u36 36),Z911,Z911⟩,⟨(R Z1658 u94 94),(R Z5771 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2681,(R (R Z7090 u7 7) u71 71),Z2681,Z2681⟩,Z3512⟩,⟨⟨(R u21 Z1101 21),Z5172,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2106 121),Z6080,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2853,(R Z7251 u98 98),Z2853,Z2853⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1106 30),Z5178,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u44 Z2128 44),Z6094,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2858,(R Z7267 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z488,(R Z4216 u36 36),Z488,Z488⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5460 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,(R Z6464 u104 104),Z2358,Z2358⟩,⟨(R u44 Z3069 44),Z7682,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u77 Z701 77),(R Z4500 u56 56),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u30 Z1506 30),(R Z5663 u36 36),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2529 121),Z6957,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3271⟩,⟨⟨Z920,Z5022,Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5782 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2687,(R (R (R Z7108 u7 7) u71 71) u98 98),Z2687,Z2687⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u85 85),Z5296,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2207,(R (R (R Z6129 u7 7) u71 71) u98 98),Z2207,Z2207⟩,⟨(R Z2911 u104 104),Z7429,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u91 Z541 91),Z4296,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1367 27),(R Z5495 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2389,(R Z6614 u104 104),Z2389,Z2389⟩,⟨(R u121 Z3138 121),(R Z7765 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z760,(R Z4564 u36 36),Z760,Z760⟩,⟨(R u30 Z1522 30),Z5690,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2574,(R Z7012 u104 104),Z2574,Z2574⟩,Z3298⟩,⟨⟨(R u91 Z971 91),Z5083,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,(R Z5813 u56 56),Z1817,Z1817⟩,⟨(R u101 Z2729 101),(R (R (R Z7136 u7 7) u71 71) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3604⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4052,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1202,Z5368,Z1202,Z1202⟩,⟨(R u44 Z2242 44),(R (R Z6156 u7 7) u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2945 121),(R Z7502 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4360,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1391 91),Z5557,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),(R (R Z6895 u7 7) u71 71),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3195,(R Z7812 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z809,(R Z4636 u56 56),Z809,Z809⟩,⟨(R u91 Z1584 91),(R Z5721 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,(R (R Z7039 u7 7) u71 71),Z2621,Z2621⟩,Z3315⟩,⟨⟨Z1016,(R Z5117 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1898 101),Z5850,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2790,(R (R Z7160 u7 7) u71 71),Z2790,Z2790⟩,Z3666⟩⟩,⟨⟨⟨Z406,Z4144,Z406,Z406⟩,⟨Z1240,Z5416,Z1240,Z1240⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z6318 u104 104),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2977 121),Z7555,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4436,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1425 91),(R Z5611 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2452 44),Z6915,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3246⟩,⟨⟨(R Z878 u85 85),Z4700,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1641,(R Z5753 u36 36),Z1641,Z1641⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7076 u7 7) u71 71),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3415⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5155 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R (R Z6032 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,Z7203,Z2806,Z2806⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1110 30),Z5184,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2150,(R (R Z6102 u7 7) u71 71),Z2150,Z2150⟩,⟨Z2890,Z7278,Z2890,Z2890⟩⟩,⟨⟨Z501,Z4244,Z501,Z501⟩,⟨(R u30 Z1324 30),(R Z5465 u36 36),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2369,Z6482,Z2369,Z2369⟩,⟨(R Z3099 u108 108),(R (R Z7744 u98 98) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z708,(R Z4516 u36 36),Z708,Z708⟩,⟨(R u30 Z1510 30),Z5673,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2553,Z6976,Z2553,Z2553⟩,Z3280⟩,⟨⟨(R Z930 u66 66),Z5033,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1737 u38 38),(R Z5787 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2691,(R (R Z7113 u7 7) u71 71),Z2691,Z2691⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5321,Z1148,Z1148⟩,⟨(R Z2220 u108 108),(R (R Z6134 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7450 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4312,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1378 91),(R Z5503 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R Z6626 u104 104),Z2414,Z2414⟩,⟨(R u121 Z3149 121),(R Z7774 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z777,(R Z4580 u36 36),Z777,Z777⟩,⟨Z1553,Z5695,Z1553,Z1553⟩,⟨Z2585,Z7024,Z2585,Z2585⟩,Z3302⟩,⟨⟨(R u91 Z980 91),Z5089,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5820,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2740 101),(R (R Z7141 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z4084 u36 36),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1209 8),(R Z5381 u36 36),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6162 u7 7) u71 71),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2949 57),Z7507,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4380,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1396 27),(R Z5577 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2440 44),(R (R Z6899 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3205,Z7836,Z3205,Z3205⟩⟩,⟨⟨Z816,Z4652,Z816,Z816⟩,⟨(R u91 Z1591 91),Z5730,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2632,(R (R (R Z7045 u7 7) u71 71) u104 104),Z2632,Z2632⟩,Z3326⟩,⟨⟨(R u68 Z1025 68),Z5129,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1939 101),(R Z5857 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2794,(R (R Z7164 u7 7) u71 71),Z2794,Z2794⟩,Z3691⟩⟩,⟨⟨⟨(R u77 (R u65 Z443 65) 77),Z4160,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1249,Z5431,Z1249,Z1249⟩,⟨Z2330,Z6354,Z2330,Z2330⟩,⟨(R u121 Z2981 121),(R Z7648 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z682,Z4452,Z682,Z682⟩,⟨(R u91 Z1429 91),Z5619,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R Z6938 u104 104),Z2465,Z2465⟩,Z3253⟩,⟨⟨Z898,(R Z4716 u56 56),Z898,Z898⟩,⟨Z1651,(R Z5758 u36 36),Z1651,Z1651⟩,⟨Z2674,(R (R Z7080 u7 7) u71 71),Z2674,Z2674⟩,Z3463⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5161 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6054,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7210,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨(R Z2166 u108 108),(R (R Z6110 u7 7) u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2898,Z7289,Z2898,Z2898⟩⟩,⟨⟨(R Z509 u66 66),Z4264,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1353,Z5475,Z1353,Z1353⟩,⟨Z2377,(R Z6552 u98 98),Z2377,Z2377⟩,⟨(R Z3103 u108 108),(R Z7755 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z723 u94 94),Z4532,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1514 30),Z5677,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2560,(R Z6992 u98 98),Z2560,Z2560⟩,(R Z3290 u56 56)⟩,⟨⟨(R Z935 u66 66),Z5066,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1788 u36 36),Z5793,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2698,(R (R Z7117 u7 7) u71 71),Z2698,Z2698⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1183,(R Z5336 u56 56),Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R (R (R Z6139 u7 7) u71 71) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2935 121),(R Z7464 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4328,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1382 91),Z5507,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6670,Z2427,Z2427⟩,⟨Z3172,(R Z7804 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z786 8),Z4596,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1560 27),(R Z5702 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),Z7029,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3306⟩,⟨⟨Z993,Z5096,Z993,Z993⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5834 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7146 u7 7) u71 71) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R Z4108 u56 56),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u8 Z1218 8),(R Z5399 u56 56),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2290 37),Z6178,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2953 57),(R Z7528 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4404,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u27 Z1401 27),(R Z5588 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,Z6905,Z2444,Z2444⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z825 u72 72),Z4668,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),Z5736,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2644,(R (R Z7050 u7 7) u71 71),Z2644,Z2644⟩,Z3373⟩,⟨⟨(R u68 Z1029 68),(R Z5138 u36 36),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1958,(R Z5863 u56 56),Z1958,Z1958⟩,⟨Z2798,(R (R Z7169 u7 7) u71 71),Z2798,Z2798⟩,Z3726⟩⟩,⟨⟨⟨Z475,(R Z4176 u56 56),Z475,Z475⟩,⟨(R Z1253 u72 72),Z5437,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2345,Z6378,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z686,Z4468,Z686,Z686⟩,⟨(R u30 (R u21 Z1449 21) 30),Z5636,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6947,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3260⟩,⟨⟨Z908,Z4728,Z908,Z908⟩,⟨(R Z1655 u94 94),(R Z5765 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2678,(R (R Z7086 u7 7) u71 71),Z2678,Z2678⟩,Z3508⟩,⟨⟨(R u21 Z1098 21),Z5165,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2093 121),(R Z6070 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z7232,Z2847,Z2847⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3835,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1137,(R Z5272 u36 36),Z1137,Z1137⟩,⟨Z2170,(R (R Z6114 u7 7) u71 71),Z2170,Z2170⟩,⟨Z2907,Z7408,Z2907,Z2907⟩⟩,⟨⟨(R u27 Z518 27),Z4280,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,(R Z5490 u56 56),Z1357,Z1357⟩,⟨Z2381,(R Z6566 u98 98),Z2381,Z2381⟩,⟨(R u57 Z3117 57),(R Z7761 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u77 Z751 77),Z4548,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1518 30),Z5684,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2565,(R Z6998 u98 98),Z2565,Z2565⟩,Z3294⟩,⟨⟨(R u27 Z954 27),Z5077,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R Z5803 u56 56),Z1801,Z1801⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z7132 u7 7) u71 71) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3882,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z5359 u56 56),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2233 44),(R (R Z6147 u7 7) u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2941 121),Z7478,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4344,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1387 91),(R Z5538 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2432,(R (R Z6889 u7 7) u71 71),Z2432,Z2432⟩,⟨Z3179,(R Z7808 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u8 Z797 8),Z4616,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1570 27),(R (R Z5713 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2600,Z7033,Z2600,Z2600⟩,Z3310⟩,⟨⟨(R Z1012 u4 4),Z5109,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1892 101),Z5845,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z7150 u7 7) u71 71) u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4124,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨(R u101 Z2310 101),Z6210,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),(R Z7541 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z657 77),Z4420,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1421 91),Z5601,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2448 44),Z6911,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3233⟩,⟨⟨Z830,Z4684,Z830,Z830⟩,⟨(R u30 Z1622 30),(R Z5747 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2649,(R (R Z7070 u7 7) u71 71),Z2649,Z2649⟩,Z3380⟩,⟨⟨(R u68 Z1034 68),Z5147,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z1969 37),(R (R Z5882 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2802,Z7188,Z2802,Z2802⟩,Z3743⟩⟩,⟨⟨⟨Z482,Z4192,Z482,Z482⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5448,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R Z6454 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7675,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4484,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1502 30),(R Z5649 u56 56),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u57 Z2490 57),Z6953,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3265⟩,⟨⟨Z913,(R Z5014 u36 36),Z913,Z913⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5773 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2683,(R (R Z7091 u7 7) u71 71),Z2683,Z2683⟩,Z3514⟩,⟨⟨(R u21 Z1102 21),(R Z5174 u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2109 121),Z6082,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2854,(R Z7252 u98 98),Z2854,Z2854⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,Z5180,Z1107,Z1107⟩,⟨(R u44 Z2130 44),Z6096,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨Z2886,(R Z7269 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z491,Z4228,Z491,Z491⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5461,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2366,Z6470,Z2366,Z2366⟩,⟨Z3074,(R Z7735 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u77 Z702 77),Z4504,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u30 Z1507 30),(R Z5669 u36 36),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2537,Z6958,Z2537,Z2537⟩,Z3274⟩,⟨⟨Z922,Z5026,Z922,Z922⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5783 u36 36) u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2688,(R (R Z7109 u7 7) u71 71),Z2688,Z2688⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5309 u56 56),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2214,(R (R (R Z6130 u7 7) u71 71) u98 98),Z2214,Z2214⟩,⟨(R u57 Z2916 57),Z7431,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4300 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1368 27),Z5496,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,(R Z6618 u104 104),Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R Z7770 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u77 Z763 77),(R Z4568 u36 36),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1524 30),Z5691,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2578,(R Z7014 u104 104),Z2578,Z2578⟩,Z3299⟩,⟨⟨(R u91 Z973 91),(R Z5084 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u68 Z1854 68),Z5814,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u101 Z2732 101),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4060,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u8 Z1204 8),(R Z5369 u56 56),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6158 u7 7) u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2946,Z7503,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z602 68),Z4364,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1392 91),Z5566,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,(R (R Z6896 u7 7) u71 71),Z2437,Z2437⟩,⟨Z3196,(R Z7813 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z810,Z4640,Z810,Z810⟩,⟨(R u91 Z1585 91),Z5722,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,(R (R Z7041 u7 7) u71 71),Z2626,Z2626⟩,Z3316⟩,⟨⟨(R u68 Z1018 68),(R Z5123 u56 56),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1899 101),Z5851,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2791,(R (R Z7161 u7 7) u71 71),Z2791,Z2791⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4148,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,Z5422,Z1242,Z1242⟩,⟨(R u101 (R u77 Z2320 77) 101),(R Z6320 u104 104),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2978 121),Z7564,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4440,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1426 91),(R (R Z5613 u36 36) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2453 44),Z6916,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3247⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨Z1642,(R Z5754 u36 36),Z1642,Z1642⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7077 u7 7) u71 71),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3417⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5156 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1998 101),Z6034,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2824,(R Z7205 u98 98),Z2824,Z2824⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1111,(R Z5187 u56 56),Z1111,Z1111⟩,⟨Z2162,(R (R Z6103 u7 7) u71 71),Z2162,Z2162⟩,⟨Z2892,Z7279,Z2892,Z2892⟩⟩,⟨⟨Z504,Z4248,Z504,Z504⟩,⟨(R u30 Z1325 30),(R Z5467 u36 36),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2371,Z6486,Z2371,Z2371⟩,⟨Z3100,(R (R Z7745 u98 98) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z710,Z4520,Z710,Z710⟩,⟨(R u30 Z1511 30),Z5674,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2554,Z6978,Z2554,Z2554⟩,Z3283⟩,⟨⟨(R Z932 u66 66),Z5039,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1765,(R Z5788 u36 36),Z1765,Z1765⟩,⟨Z2692,(R (R Z7114 u7 7) u71 71),Z2692,Z2692⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3864,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 Z1152 21),Z5322,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2221 u108 108),(R (R Z6136 u7 7) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),Z7459,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4316,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),(R Z5504 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,Z6654,Z2415,Z2415⟩,⟨Z3155,Z7789,Z3155,Z3155⟩⟩,⟨⟨(R u8 Z779 8),(R Z4584 u36 36),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1554 27),Z5696,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),Z7025,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3303⟩,⟨⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5821,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z7142 u7 7) u71 71),Z2753,Z2753⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4088,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1212,Z5383,Z1212,Z1212⟩,⟨Z2276,(R (R Z6164 u7 7) u71 71),Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z7509,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4384 u36 36),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1397 27),(R Z5582 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2441 44),(R (R Z6900 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3206 u94 94),Z7839,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z819,Z4656,Z819,Z819⟩,⟨(R u91 Z1592 91),Z5731,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R (R Z7047 u7 7) u71 71),Z2639,Z2639⟩,Z3339⟩,⟨⟨Z1026,Z5131,Z1026,Z1026⟩,⟨(R u101 Z1940 101),(R Z5858 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2795,(R (R Z7165 u7 7) u71 71),Z2795,Z2795⟩,Z3692⟩⟩,⟨⟨⟨(R u77 (R u65 Z450 65) 77),Z4164,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1250 u72 72),Z5432,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2339,(R Z6362 u98 98),Z2339,Z2339⟩,⟨(R u121 Z2982 121),Z7655,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u30 Z683 30),(R Z4456 u56 56),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1430 91),(R Z5621 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,Z6940,Z2471,Z2471⟩,Z3257⟩,⟨⟨Z901,(R Z4719 u56 56),Z901,Z901⟩,⟨Z1652,(R Z5759 u36 36),Z1652,Z1652⟩,⟨Z2675,(R (R Z7081 u7 7) u71 71),Z2675,Z2675⟩,Z3491⟩,⟨⟨Z1095,Z5162,Z1095,Z1095⟩,⟨Z2064,Z6056,Z2064,Z2064⟩,⟨Z2837,Z7212,Z2837,Z2837⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1115 30),Z5192,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6111 u7 7) u71 71),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2900,Z7399,Z2900,Z2900⟩⟩,⟨⟨(R Z510 u66 66),Z4268,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1354 u94 94),Z5479,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2378,(R Z6554 u98 98),Z2378,Z2378⟩,⟨Z3105,(R Z7756 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u30 Z1515 30),Z5678,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2561,(R Z6995 u98 98),Z2561,Z2561⟩,Z3291⟩,⟨⟨Z936,Z5070,Z936,Z936⟩,⟨Z1797,(R Z5798 u56 56),Z1797,Z1797⟩,⟨Z2699,(R (R (R Z7128 u7 7) u71 71) u98 98),Z2699,Z2699⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5354,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2227 44),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2937 121),(R Z7467 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z560,(R Z4332 u36 36),Z560,Z560⟩,⟨(R u91 Z1383 91),Z5508,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,(R (R Z6884 u7 7) u71 71),Z2429,Z2429⟩,⟨(R u30 Z3173 30),(R Z7805 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u8 Z791 8),Z4600,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1564 27),(R Z5703 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2592 u98 98),Z7030,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3307⟩,⟨⟨Z1002,Z5097,Z1002,Z1002⟩,⟨(R u101 Z1889 101),(R Z5839 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7147 u7 7) u71 71) u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4112,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1228,Z5401,Z1228,Z1228⟩,⟨(R Z2299 u13 13),Z6186,(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u57 Z2954 57),(R Z7529 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 Z650 77),(R Z4408 u56 56),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u27 Z1402 27),Z5591,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,(R Z6907 u98 98),Z2445,Z2445⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z827 u72 72),Z4672,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1606,Z5737,Z1606,Z1606⟩,⟨Z2645,(R (R Z7051 u7 7) u71 71),Z2645,Z2645⟩,Z3375⟩,⟨⟨(R u68 Z1031 68),(R Z5144 u56 56),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 Z1959 37),(R Z5869 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2799,(R (R Z7170 u7 7) u71 71),Z2799,Z2799⟩,Z3727⟩⟩,⟨⟨⟨Z478,Z4180,Z478,Z478⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2348,Z6382,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u30 Z687 30),Z4472,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u77 Z1489 77),Z5641,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨(R Z2485 u104 104),(R Z6949 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3262⟩,⟨⟨Z909,Z4732,Z909,Z909⟩,⟨(R Z1656 u94 94),(R Z5767 u36 36),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2679,(R (R (R Z7087 u7 7) u71 71) u104 104),Z2679,Z2679⟩,Z3509⟩,⟨⟨(R u21 Z1099 21),Z5169,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u121 Z2096 121),(R Z6072 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,Z7235,Z2850,Z2850⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R Z5276 u36 36),Z1140,Z1140⟩,⟨(R u44 Z2172 44),(R (R Z6121 u7 7) u71 71),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2908 u104 104),(R Z7424 u98 98),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z4284,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1358 u94 94),Z5491,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2382,(R Z6570 u104 104),Z2382,Z2382⟩,⟨(R u57 Z3118 57),(R Z7762 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u77 Z753 77),Z4552,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1519 30),Z5687,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2567,(R Z6999 u98 98),Z2567,Z2567⟩,Z3295⟩,⟨⟨(R u91 Z964 91),Z5079,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7133 u7 7) u71 71) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3883,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1199 u71 71),Z5360,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2235 44),(R (R Z6148 u7 7) u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2942 121),Z7481,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u44 Z581 44),Z4348,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u91 Z1388 91),(R Z5542 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2433,(R (R (R Z6891 u7 7) u71 71) u98 98),Z2433,Z2433⟩,⟨Z3186,(R Z7809 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z804,Z4620,Z804,Z804⟩,⟨(R u27 Z1571 27),(R Z5715 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2606,Z7034,Z2606,Z2606⟩,Z3311⟩,⟨⟨(R Z1013 u4 4),Z5112,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1894 101),(R Z5847 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2780,(R (R (R Z7151 u7 7) u71 71) u104 104),Z2780,Z2780⟩,Z3645⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4128,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1234,(R Z5412 u56 56),Z1234,Z1234⟩,⟨(R u101 (R u77 Z2311 77) 101),Z6214,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z2974 121),(R Z7543 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z660 77),Z4424,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1422 91),(R Z5604 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z6912,Z2449,Z2449⟩,Z3234⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4688,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1626,(R Z5748 u56 56),Z1626,Z1626⟩,⟨Z2651,(R (R (R Z7072 u7 7) u71 71) u98 98),Z2651,Z2651⟩,Z3392⟩,⟨⟨(R u68 Z1035 68),(R Z5148 u36 36),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z1970 37),(R (R Z6029 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2803,(R Z7192 u98 98),Z2803,Z2803⟩,Z3745⟩⟩,⟨⟨⟨Z483,Z4196,Z483,Z483⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5451,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R Z6456 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7676,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4488,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1503 30),Z5656,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u121 Z2516 121),Z6954,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩,⟨⟨Z914,(R Z5018 u36 36),Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5775 u36 36) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2684,(R (R Z7092 u7 7) u71 71),Z2684,Z2684⟩,Z3515⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),Z5175,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2112,Z6084,Z2112,Z2112⟩,⟨Z2855,(R Z7253 u98 98),Z2855,Z2855⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32885 ok32885)
